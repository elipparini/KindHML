"""Completion of the states of the fuzzer by the solver (DESIGN.md, Sect. 6, "Completion").

Random transactions reach deep states cheaply, but miss narrow ones: on lending_int_v4,
Health_non_interference fails only from a borrower exactly at the health threshold, and no
state among 427,000 random ones was such. From a reachable state s of the fuzzer, the solver
looks for one more transaction after which the property phi is false. For each procedure g,
sender u (a user) and choice of the address arguments of g, the query is

    s2 = trans(s, tx(u, g, x))  and  not s2.revert  and  not phi(s2)

over the next state s2 and the other arguments x of g (numbers, booleans); phi(s2) is the
property on a free state (`FormulaEncoder.prop`), encoded and translated once, and trans is
the transition term of g (`FormulaEncoder.trans_term`). For each state of the fuzzer, its
values are substituted for s and the formula is simplified: with s concrete, the fields that
make the arithmetic nonlinear (an interest index, a price) are numbers. The queries go to z3
through its Python API, in this process: through Kind 2, each took 2-3 s, of which z3 used
0.15-0.5 s; here 14-50 ms (2026-11-05).

The translation is not exact: addresses and methods are integers, and division follows
SMT-LIB. It need not be: a model only proposes a transaction; the reference interpreter runs
it from s, and the caller checks phi exactly at the new state (the exact check of the
fuzzer); only a confirmed state is a counterexample, reached by the transactions of s and
the proposed one.

The states (`Completion.candidates`), in alternating batches:
* if the free-state check gave a counterexample to induction s*, the closest state to s* of
  each random trace walking towards it, with a distance relative to the values of s*
  (`distance`);
* the states of random traces whose abstract key has fewer than `per_key` states taken (1 at
  first, doubled when no state is found). The key of a state has, for each entry of the
  fields (and balances) read by phi, its sign (its value, for addresses and booleans) and
  whether it differs from its value just after the constructors: on lending_int_v4, states
  with a debt, collateral and an accrued index come early, without naming these fields."""
from __future__ import annotations

import itertools
import math
import os
import time
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Deque, Dict, Iterator, List, Optional, Tuple

import z3

from . import calllog
from . import direct as D
from . import lustre as L
from . import syntax as S
from .concrete import state_literal
from .enumeration import free
from .encode_trans import (BLOCKS, REVERT, ST, TX, addr_const, base_type, default_value,
                           param_var, proc_const)
from .fuzz import (GUIDED_RANDOM, GUIDED_TRIES, INT_DOMAIN, MAX_STEPS, RETRIES, _key,
                   _number, locations)
from .lustre_subst import eq
from .model import System
from .reference import FormulaEvaluator, State, Tx

# z3's limit per query: they took 14-50 ms on the lending families (2026-11-05); 11 of about
# 60,000 were undecided within 2 s
QUERY_SECONDS = 2.0
# the time of a batch of random traces from which the states with new keys are taken: the
# fuzzer makes thousands of states per second, and a state costs about 0.5 s of queries
SELECT_SECONDS = 2.0
# the search towards the premise of the property (`premise`; `verify._rounds` uses it for the
# properties that the enumeration covers); off with KINDHML_PREMISE_COMPLETION=0
PREMISE = os.environ.get("KINDHML_PREMISE_COMPLETION", "1") != "0"
# random walks from the states that satisfy the premise (`Completion._region`): their length,
# the seeds kept, and the time of a batch of walks
REGION_STEPS = 4
REGION_SEEDS = 1000
REGION_SECONDS = 1.0
SEED_CALLS = 4 * MAX_STEPS      # at most, besides the constructors, in a trace of a seed
# walks of the fuzzer towards the premise (`_PremiseDistance`, the source "premise" of
# `Completion.candidates`); off with KINDHML_PREMISE_DISTANCE=0
PREMISE_DISTANCE = os.environ.get("KINDHML_PREMISE_DISTANCE", "1") != "0"
# the local search from the states of the premise found by the walks (`robust.py`), every
# other call of the walks of the fuzz task (`Completion.local_states`); off with
# KINDHML_LOCAL_SEARCH=0
LOCAL_SEARCH = os.environ.get("KINDHML_LOCAL_SEARCH", "1") != "0"
# the test of the premise before the exact checks of the fuzz task (`premise_test`, used by
# `verify._rounds` for the properties that the enumeration does not cover); off with
# KINDHML_PREMISE_FILTER=0
PREMISE_FILTER = os.environ.get("KINDHML_PREMISE_FILTER", "1") != "0"


def applicable(e: S.Expr) -> bool:
    """Whether phi can be checked after one more transaction: no `old`, `lastReverted` or
    `block.number` outside its modalities (they would denote the added transaction)."""
    def visit(x, top: bool) -> bool:
        if top and isinstance(x, (S.Old, S.Reverted, S.BlockNum)):
            return False
        if isinstance(x, S.Modal):
            return all(visit(y, top) for y in (x.sender, x.proc, x.value, x.blocks) + x.args)
        for name in getattr(x, "__dataclass_fields__", ()):
            v = getattr(x, name)
            for y in (v if isinstance(v, tuple) else (v,)):
                if isinstance(y, S.Expr) and not visit(y, top):
                    return False
        return True
    return visit(e, True)


def _state_predicate(e: S.Expr) -> bool:
    """e is about one state: no modality, quantifier, `old`, `lastReverted` or
    `block.number`."""
    if isinstance(e, (S.Modal, S.Quant, S.Old, S.Reverted, S.BlockNum)):
        return False
    for name in getattr(e, "__dataclass_fields__", ()):
        v = getattr(e, name)
        for y in (v if isinstance(v, tuple) else (v,)):
            if isinstance(y, S.Expr) and not _state_predicate(y):
                return False
    return True


def premise(prop: S.Property) -> Optional[S.Expr]:
    """The premise of a property `forall u . A1 -> forall v . A2 -> ... -> C`, with the Ai
    about one state: `exists u . exists v . A1 && A2 && ...`, without the quantifiers whose
    variable does not occur in the Ai (often a method and its arguments); None if there is no
    such antecedent. Every counterexample satisfies it at its state (the negation of the
    property is `exists u . A1 && exists v . A2 && ... && !C`; dropping a quantifier only
    weakens it), and it has no modality and no quantifier over the arguments of calls, so the
    solver decides it at once where the negation of the property has them (lending-amm int
    Liquidation_attack_any: universals over methods and calldataargs records)."""
    qs, parts, e = [], [], prop.formula
    while True:
        if isinstance(e, S.Quant) and e.kind == "forall":
            qs.append(e)
            e = e.body
        elif isinstance(e, S.BinOp) and e.op == "->" and _state_predicate(e.left):
            parts.append(e.left)
            e = e.right
        else:
            break
    if not parts:
        return None
    body = parts[0]
    for x in parts[1:]:
        body = S.BinOp("&&", body, x)
    for q in reversed(qs):
        if q.var in free(body):
            body = S.Quant("exists", q.var, q.type, body, nullable=q.nullable)
    return body


def premise_test(prop: S.Property, system: System) -> Optional[Callable[[State], bool]]:
    """A test of the premise of the property (`premise`) at a state of the interpreter, for
    the exact checks of the fuzz task (DESIGN.md Sect. 7.12): False only at a state where the
    premise is false, which is no counterexample (Lemma of Sect. 7.11); True if the
    evaluation has unspecified values (an unguarded division). None if there is no premise,
    or if its evaluation is not exact: a quantifier over numbers, which the evaluator bounds.
    On lending_amm_real_v2 Liquidation_attack_exists, all 3,183 exact checks of a run (1200
    s, about 0.6 s each) were at states outside the premise (2026-12-17)."""
    goal = premise(prop)
    if goal is None or not _finite_quantifiers(goal):
        return None
    evaluator = FormulaEvaluator(system, INT_DOMAIN)

    def test(st: State) -> bool:
        try:
            return evaluator.holds(goal, [st])
        except (ZeroDivisionError, KeyError, TypeError):
            return True
    return test


def _finite_quantifiers(e: S.Expr) -> bool:
    """Every quantifier of e ranges over a finite type (addresses, booleans, methods)."""
    if isinstance(e, S.Quant) and e.type not in (S.ADDRESS, S.BOOL, S.METHOD):
        return False
    for name in getattr(e, "__dataclass_fields__", ()):
        v = getattr(e, name)
        for y in (v if isinstance(v, tuple) else (v,)):
            if isinstance(y, S.Expr) and not _finite_quantifiers(y):
                return False
    return True


def _conjuncts(e: S.Expr) -> List[S.Expr]:
    if isinstance(e, S.BinOp) and e.op == "&&":
        return _conjuncts(e.left) + _conjuncts(e.right)
    return [e]


# how far x op y is from holding (0: it holds), for numbers
_GAPS = {"<": lambda x, y: 0 if x < y else x - y + 1,
         "<=": lambda x, y: max(0, x - y),
         ">": lambda x, y: 0 if x > y else y - x + 1,
         ">=": lambda x, y: max(0, y - x),
         "==": lambda x, y: abs(x - y),
         "!=": lambda x, y: 0 if x != y else 1}


class _PremiseDistance:
    """The distance of a state to the premise `exists u . A1 && ... && Ak` (`premise`): the
    least, over the values of u, of the sum over the conjuncts of 0 if it holds, else 1 plus,
    for a comparison of numbers, its gap relative to the larger value (at most 1), as the
    branch distance of search-based testing. 0 exactly at the states of the premise (with
    the bounded domains of the evaluator for u: addresses in our families)."""

    def __init__(self, goal: S.Expr, evaluator: FormulaEvaluator):
        self.ev = evaluator
        qs, e = [], goal
        while isinstance(e, S.Quant) and e.kind == "exists":
            qs.append(e)
            e = e.body
        self.names = [q.var for q in qs]
        self.domains = [evaluator.values(q.type) for q in qs]
        self.parts = _conjuncts(e)

    def __call__(self, st: State) -> float:
        best = math.inf
        for vals in itertools.product(*self.domains):
            env, d = dict(zip(self.names, vals)), 0.0
            for p in self.parts:
                d += self._part(p, [st], env)
                if d >= best:
                    break
            if d < best:
                best = d
                if best == 0:
                    break
        return best

    def _part(self, p: S.Expr, seq, env) -> float:
        try:
            if isinstance(p, S.BinOp) and p.op in _GAPS:
                x, y = self.ev.eval(p.left, seq, env), self.ev.eval(p.right, seq, env)
                if _number(x) and _number(y):
                    gap = _GAPS[p.op](x, y)
                    return 0.0 if gap <= 0 else 1.0 + min(1.0, gap / max(1, abs(x), abs(y)))
            return 0.0 if self.ev.eval(p, seq, env) else 1.0
        except (ZeroDivisionError, KeyError, TypeError, ValueError):
            return 2.0


def distance(st: State, target: Dict[tuple, object]) -> float:
    """The distance from a state to the target values (by location, `fuzz.locations`): the
    sum of the differences of the numbers, each relative to max(1, |target value|), plus 1 for
    each other value that differs. `fuzz.distance` sums the absolute differences, so that one
    large value decides: the counterexample to induction of lending_int_v4
    Health_non_interference has xr0 = 1 where the reachable states have 1000, and the closest
    states then ignored the debts (2026-11-05: counterexample after 97 s with that distance,
    after 6-39 s in 4 seeds with this one)."""
    have, d = locations(st), 0.0
    for loc, v in target.items():
        x = have.get(loc)
        if _number(x) and _number(v):
            d += abs(x - v) / max(1, abs(v))
        elif x != v:
            d += 1
    return d


def _reads(e: S.Expr) -> Tuple[List[Tuple[str, str]], bool]:
    """The fields (contract, name) read by e, and whether it reads balances."""
    fields, balance = set(), [False]

    def visit(x):
        if isinstance(x, S.Field):
            fields.add((x.contract, x.name))
        if isinstance(x, S.Balance):
            balance[0] = True
        for name in getattr(x, "__dataclass_fields__", ()):
            v = getattr(x, name)
            for y in (v if isinstance(v, tuple) else (v,)):
                if isinstance(y, S.Expr):
                    visit(y)
    visit(e)
    return sorted(fields), balance[0]


class _Translator(D._Translator):
    """`direct._Translator` with the values of enumerated types (addresses, methods) as
    integers, so that a formula with address fields is in its fragment (inexact: see the
    module docstring)."""

    def __init__(self, decls: D.Declarations):
        super().__init__(decls)
        self.ids: Dict[str, int] = {}
        for constants in decls.enums.values():
            for c in constants:
                self.ids.setdefault(c, len(self.ids))

    def constant(self, name: str, typ: str):
        if typ in self.decls.enums:
            if name not in self.free:
                self.free[name] = z3.Int(name)
            return self.free[name]
        return super().constant(name, typ)

    def _run(self, e: L.LExpr, env):
        if isinstance(e, L.Var) and e.name not in env.values and e.name.startswith(("A_", "P_")):
            return z3.IntVal(self.ids[e.name])
        if isinstance(e, L.Quant) and any(t in self.decls.enums for _, t in e.vars):
            bound = {n: (z3.Int(f"{n}__{next(self.fresh)}") if t in self.decls.enums
                         else D._scalar(f"{n}__{next(self.fresh)}", t, self.decls))
                     for n, t in e.vars}
            body = self.run(e.body, D._Env({**env.values, **bound}))
            q = z3.ForAll if e.kind == "forall" else z3.Exists
            return q(list(bound.values()), body)
        return super()._run(e, env)


class _Substitution:
    """The values of the fields of a concrete state for the symbols of the queries, for
    `z3.substitute` on every query of the state. The sorts are checked once here; z3.substitute
    checks them at each call, in Python: on lending-amm int Liquidation_attack_any (2 users,
    198 queries a state), 0.14 s a state against 0.015 s with this, with equal results
    (2026-12-15)."""

    def __init__(self, pairs: List[Tuple[z3.ExprRef, z3.ExprRef]]):
        for a, b in pairs:
            if not a.sort().eq(b.sort()):
                raise z3.Z3Exception(f"substitution of {a} by {b}: sorts differ")
        self.pairs = pairs                  # kept: the arrays refer to their terms
        n = len(pairs)
        self.n = n
        self.frm, self.to = (z3.z3.Ast * n)(), (z3.z3.Ast * n)()
        for i, (a, b) in enumerate(pairs):
            self.frm[i], self.to[i] = a.as_ast(), b.as_ast()

    def apply(self, f: z3.ExprRef) -> z3.ExprRef:
        if not self.n:
            return f
        # as z3.substitute, without its checks
        return z3.z3._to_expr_ref(z3.z3.Z3_substitute(f.ctx_ref(), f.as_ast(), self.n,
                                                      self.frm, self.to), f.ctx)


@dataclass
class _Query:
    contract: str
    proc: str
    sender: str
    addresses: Dict[str, str]           # the address arguments, fixed
    variables: Dict[str, z3.ExprRef]    # the other arguments, value, blocks: by name
    formula: z3.BoolRef


def _python(v: z3.ExprRef):
    if z3.is_true(v) or z3.is_false(v):
        return z3.is_true(v)
    if z3.is_int_value(v):
        return v.as_long()
    if z3.is_rational_value(v):
        return Fraction(v.numerator_as_long(), v.denominator_as_long())
    raise ValueError(f"no value for {v}")


class Completion:
    """The completion queries of a property with the users of `checks` (see the module
    docstring), and the states of the fuzzer still to complete. With `goal` (`premise`), the
    queries look for a transaction after which the goal holds, instead of the negation of the
    property; the exact check of the caller decides the property at the new state."""

    def __init__(self, checks, prop: S.Property, goal: Optional[S.Expr] = None):
        self.checks, self.prop, self.goal = checks, prop, goal
        self.system: System = checks.enc.system
        self.tr = _Translator(D.Declarations.of(checks._program()))
        self.s, s2 = D._Sym("s", ST), D._Sym("s2", ST)
        env = D._Env({"s": self.s, "s2": s2})
        if goal is None:
            not_phi = z3.Not(self.tr.run(checks.fenc.prop(prop, L.Var("s2")), env))
        else:                   # no guard: the states of the fuzzer have every contract
            not_phi = self.tr.run(checks.fenc.prop(S.Property(prop.name, goal), L.Var("s2"),
                                                   contracts=()), env)
        done = z3.Not(self.tr.field(s2, REVERT))
        self.queries: List[_Query] = []
        for c, p in self.system.methods:
            if p.name == S.CONSTRUCTOR:
                continue
            choices: List[Dict[str, str]] = [{}]
            for x in p.params:
                if x.type == S.ADDRESS:
                    choices = [{**ch, x.name: a} for ch in choices for a in self.system.addresses]
            for sender in self.system.users:
                for ch in choices:
                    tx, variables = self._transaction(c, p, sender, ch)
                    nxt = checks.fenc.trans_term(
                        S.Modal(S.NullLit(), c.name, S.ProcConst(c.name, p.name), (),
                                S.IntLit(0), S.IntLit(0), S.BoolLit(True)), L.Var("s"), tx)
                    step = self.tr.run(eq(L.Var("s2"), nxt),
                                       D._Env({"s": self.s, "s2": s2, **variables}))
                    self.queries.append(_Query(c.name, p.name, sender, ch,
                                               {n[2:]: v for n, v in variables.items()},
                                               z3.And(step, done, not_phi)))
        self.read, self.balance = _reads(prop.formula if goal is None else goal)
        # the states taken, by key: at most `per_key` each, doubled when a batch finds no
        # state below it (the keys are finitely many: on lending_int_v4, 302 with 2 users,
        # all seen within 600 s)
        self.keys: Dict[tuple, int] = {}
        self.per_key = 1
        self.taken: set = set()             # the states taken (`fuzz._key`)
        self.turn = 0                       # alternation of the sources (`candidates`)
        # states to complete, by source ("near": closest to the counterexample to induction,
        # "keys"), each with the index of its next query; and the states completed by source
        self.queues: Dict[str, Deque[Tuple[List[Tx], State, int]]] = {
            "near": deque(), "keys": deque(), "premise": deque()}
        self.completed: Dict[str, int] = {"near": 0, "keys": 0, "premise": 0}
        self.resume: Optional[str] = None   # the source of a state not finished
        # with a goal: the states that satisfy it (seeds of the random walks of `_region`),
        # and the proposals of the walks
        self.evaluator = FormulaEvaluator(self.system, INT_DOMAIN) if goal is not None else None
        # and the distance to it, for the walks of the fuzzer towards it ("premise")
        self.toward = (_PremiseDistance(goal, self.evaluator)
                       if goal is not None and PREMISE_DISTANCE else None)
        self.seeds: Deque[Tuple[List[Tx], State]] = deque(maxlen=REGION_SEEDS)
        self.walks = 0
        self.region_found = 0
        self.fuzz_turn = 0                  # the walks of the fuzz task (`verify._rounds`)
        self.walk_turn = 0                  # those towards the premise or inside it
        self.local = None                   # the local search (`local_states`)

    @staticmethod
    def make(checks, prop: S.Property, goal: Optional[S.Expr] = None
             ) -> Optional["Completion"]:
        """The completion of `prop` (towards `goal` if given), or None if it does not apply
        (`applicable`) or its formula is outside the translation (e.g. records under
        quantifiers, mode "exists")."""
        if not applicable(prop.formula if goal is None else goal):
            return None
        try:
            return Completion(checks, prop, goal)
        except (D.NotApplicable, z3.Z3Exception, RecursionError, KeyError, ValueError):
            return None

    def _transaction(self, c: S.Contract, p: S.Procedure, sender: str,
                     addresses: Dict[str, str]):
        """The transaction record of a call of p by `sender`, with the address arguments
        given and the others variables (x_name, x_value, x_blocks), and the z3 variables."""
        system, variables = self.system, {}

        def variable(name: str, typ: str) -> L.LExpr:
            variables[f"x_{name}"] = D._scalar(f"x_{name}", typ, self.tr.decls)
            return L.Var(f"x_{name}")
        amount = system.program.balance_type
        fields = {"sender": L.Var(addr_const(sender)), "cx": L.Var(addr_const(c.name)),
                  "fx": L.Var(proc_const(c.name, p.name)),
                  "value": (variable("value", base_type(amount)) if p.payable
                            else default_value(amount, system))}
        for v in system.param_vars:
            fields[param_var(v.contract, v.proc, v.name)] = default_value(v.type, system)
        for x in p.params:
            fields[param_var(c.name, p.name, x.name)] = (
                L.Var(addr_const(addresses[x.name])) if x.type == S.ADDRESS
                else variable(x.name, base_type(x.type)))
        if system.uses_block_num:
            fields[BLOCKS] = variable("blocks", "int")
        tx = L.record(TX, [(n, fields[n]) for n, _ in self.checks.enc.tx_fields()])
        return tx, variables

    # ------------------------------------------------------------------ states

    def key(self, st: State, st0: State) -> tuple:
        def abstract(v, v0):
            if isinstance(v, (bool, str)):
                return (v, v != v0)
            return ((v > 0) - (v < 0), v != v0)
        out = []
        for k in self.read:
            v, v0 = st.fields[k], st0.fields[k]
            if isinstance(v, dict):
                out += [abstract(v[a], v0[a]) for a in sorted(v)]
            else:
                out.append(abstract(v, v0))
        if self.balance:
            out += [abstract(st.balance[a], st0.balance[a]) for a in sorted(st.balance)]
        return tuple(out)

    def _new_states(self, fuzzer, stream: str, seconds: float) -> List[Tuple[List[Tx], State]]:
        """The states of random traces of `stream` whose key has fewer than `per_key` states
        taken, within `seconds`; if there is none, `per_key` is doubled."""
        out = []
        end = time.time() + seconds
        while time.time() < end:
            st0 = None
            for txs, st in fuzzer.traces(stream):
                if time.time() >= end:
                    break
                if not all(st.constructed.values()):
                    continue
                st0 = st0 or st
                k = self.key(st, st0)
                if self.keys.get(k, 0) < self.per_key and _key(st) not in self.taken:
                    self.keys[k] = self.keys.get(k, 0) + 1
                    self.taken.add(_key(st))
                    out.append((txs, st))
        if not out:
            self.per_key *= 2
        return out

    def _closest_states(self, fuzzer, stream: str, measure: Callable[[State], float],
                        seconds: float) -> List[Tuple[List[Tx], State]]:
        """The closest state (least `measure`: the distance to a counterexample to induction,
        or to the premise) of each trace of `stream` walking towards it, as `Fuzzer._guided`
        does, within `seconds`, if not taken before."""
        methods = [(c, p) for c, p in self.system.methods if p.name != S.CONSTRUCTOR]
        out = []
        end = time.time() + seconds
        while methods and time.time() < end:
            start = fuzzer.constructed(stream)
            if start is None:
                continue
            txs, st = start
            best = (measure(st), txs, st)
            for _ in range(MAX_STEPS):
                if time.time() >= end:
                    break
                steps = []
                for _ in range(GUIDED_TRIES):
                    tx = fuzzer.transaction(*fuzzer.rnd.choice(methods), st)
                    nxt = fuzzer.interp.step(st, tx)
                    if not nxt.revert:
                        steps.append((measure(nxt), tx, nxt))
                if not steps:
                    break
                d, tx, st = (fuzzer.rnd.choice(steps) if fuzzer.rnd.random() < GUIDED_RANDOM
                             else min(steps, key=lambda s: s[0]))
                txs = txs + [tx]
                if d < best[0]:
                    best = (d, txs, st)
            if _key(best[2]) not in self.taken:
                self.taken.add(_key(best[2]))
                out.append((best[1], best[2]))
        return out

    def _target(self, guide: Optional[Dict[tuple, object]]) -> Optional[Dict[tuple, object]]:
        """The values of a counterexample to induction (`fuzz.locations`) at the addresses of
        this system (it may have been found with more users)."""
        if not guide:
            return None
        addresses = set(self.system.addresses)
        out = {loc: v for loc, v in guide.items()
               if (loc[0] is not None or loc[1] in addresses)
               and (len(loc) < 3 or loc[2] in addresses)
               and (not isinstance(v, str) or v in addresses)}
        return out or None

    def _holds(self, st: State) -> bool:
        """The goal at st (bounded evaluation: its quantifiers are over addresses in our
        families; over numbers it may miss a witness, which only loses a seed)."""
        try:
            return bool(self.evaluator.holds(self.goal, [st]))
        except (ZeroDivisionError, KeyError, TypeError):
            return False

    def _seed(self, txs: List[Tx], st: State) -> None:
        if self.goal is not None and self._holds(st):
            self.seeds.append((txs, st))

    def _region(self, fuzzer, seconds: float) -> List[Tuple[List[Tx], State, Tx]]:
        """Random walks of `REGION_STEPS` transactions from the seeds, in turn, within
        `seconds`: each new state of a walk that satisfies the goal is proposed (prefix,
        state, transaction) and becomes a seed. The solver reaches the states of the premise,
        which random traces rarely do; the walks then vary them cheaply (the interpreter
        runs thousands of transactions per second), and the exact check decides each. A walk
        stops at `SEED_CALLS` calls: the new seeds extend the old ones, and on the AMM with real
        numbers and 3 users their fractions grew past 4,300 digits within 2 minutes of walks
        without checks (`_key` then raised ValueError, 2026-12-18)."""
        methods = [(c, p) for c, p in self.system.methods if p.name != S.CONSTRUCTOR]
        out: List[Tuple[List[Tx], State, Tx]] = []
        end = time.time() + seconds
        longest = len(self.system.contracts) + SEED_CALLS
        while self.seeds and time.time() < end:
            txs, st = self.seeds[self.walks % len(self.seeds)]
            self.walks += 1
            for _ in range(REGION_STEPS):
                if len(txs) >= longest:
                    break
                nxt = None
                for _ in range(1 + RETRIES):
                    tx = fuzzer.transaction(*fuzzer.rnd.choice(methods), st)
                    nxt = fuzzer.interp.step(st, tx)
                    if not nxt.revert:
                        break
                if nxt.revert:
                    break
                if _key(nxt) not in self.taken and self._holds(nxt):
                    self.taken.add(_key(nxt))
                    out.append((txs, st, tx))
                    self.seeds.append((txs + [tx], nxt))
                txs, st = txs + [tx], nxt
        self.region_found += len(out)
        return out

    def local_states(self, fuzzer, seconds: float) -> List[Tuple[List[Tx], State]]:
        """The states proposed within `seconds` by the local search (`robust.LocalSearch`),
        which restarts at the seeds."""
        if self.local is None:
            from .robust import LocalSearch
            self.local = LocalSearch(fuzzer, self.prop, self.goal, self.seeds,
                                     stream=f"local:{self.prop.name}")
        return [(calls, st) for calls, st, _ in self.local.run(seconds)]

    # ------------------------------------------------------------------ queries

    def candidates(self, fuzzer, deadline: float,
                   guide: Optional[Dict[tuple, object]] = None
                   ) -> Iterator[Tuple[List[Tx], State, Tx]]:
        """Transactions proposed by the queries (prefix, state, transaction), until
        `deadline`; a state not finished goes on first at the next call. With a
        counterexample to induction (`guide`, by location), the states closest to it
        alternate, one by one, with the states chosen by key: on lending_int_v4
        Health_non_interference, the closest states led to a counterexample in 6-39 s in 4
        seeds, the keys in 86 s, 111 s and twice not in 600 s; on lending_int_v2, 13-148 s
        against 32-40 s (2026-11-05). The keys keep the search going where the
        counterexample to induction is misleading. The alternation is by state, not by
        batch: a batch of closest states (40-70 states, about 0.4 s of queries each) took
        all the windows of the first rounds (2-3 s each), and lending_int_v4
        Deposit_reversibility, refuted by the keys in 14 s alone, waited for the fuzzer
        (155 s, against 20 s without the completion; 2026-11-06). The closest states go
        first: on lending_int_v3 Net_worth_preserved, the first closest state gives a
        counterexample with 7 queries in the first window (33 s); with a state by key first,
        it waited for a later round (215 s, 2026-11-06)."""
        stream = f"complete:{self.prop.name}"
        target = self._target(guide)
        sources = ("near", "keys") if target else ("keys",)
        if self.goal is not None:
            sources = sources[:-1] + (("premise",) if self.toward is not None else ()) \
                + ("keys", "region")
        while time.time() < deadline - 0.5:
            if self.resume is not None:     # a state not finished at the last call
                source, self.resume = self.resume, None
            else:                           # the closest states first
                source = sources[self.turn % len(sources)]
                self.turn += 1
            if source == "region":
                yield from self._region(fuzzer, min(REGION_SECONDS,
                                                    (deadline - time.time()) / 4))
                continue
            queue = self.queues[source]
            if not queue:
                seconds = min(SELECT_SECONDS, (deadline - time.time()) / 4)
                if source == "near":
                    queue.extend((txs, st, 0) for txs, st in self._closest_states(
                        fuzzer, f"{stream}:guided", lambda x: distance(x, target), seconds))
                elif source == "premise":
                    queue.extend((txs, st, 0) for txs, st in self._closest_states(
                        fuzzer, f"{stream}:premise", self.toward, seconds))
                if not queue:               # no new closest state: a state by key
                    source, queue = "keys", self.queues["keys"]
                if not queue:
                    queue.extend((txs, st, 0)
                                 for txs, st in self._new_states(fuzzer, stream, seconds))
                if not queue:
                    continue                # per_key was doubled, or the time is over
            txs, st, i = queue.popleft()
            if i == 0:
                self._seed(txs, st)         # a state of the fuzzer already in the premise
            literal = self.tr.run(state_literal(st, self.system, self.checks.enc), D._Env({}))
            pairs: List[Tuple[z3.ExprRef, z3.ExprRef]] = []
            self._pairs(self.s, literal, pairs)
            pairs = _Substitution(pairs)
            for j in range(i, len(self.queries)):
                left = deadline - time.time()
                if left <= 0.5:
                    queue.appendleft((txs, st, j))
                    self.resume = source
                    return
                tx = self._ask(self.queries[j], pairs, min(QUERY_SECONDS, left))
                if tx is not None:
                    if self.goal is not None:
                        nxt = fuzzer.interp.step(st, tx)
                        if not nxt.revert:
                            self.taken.add(_key(nxt))
                            self._seed(txs + [tx], nxt)
                    yield txs, st, tx
            self.completed[source] += 1

    def _pairs(self, sym, value, out: list) -> None:
        for f in self.tr.fields(sym):
            a, b = self.tr.field(sym, f), value[f]
            if isinstance(a, D._Sym):
                self._pairs(a, b, out)
            else:
                out.append((a, b))

    def _ask(self, q: _Query, pairs: "_Substitution", seconds: float) -> Optional[Tx]:
        f = z3.simplify(pairs.apply(q.formula))
        if z3.is_false(f):
            return None
        solver = z3.Solver()
        solver.set("timeout", max(1, int(seconds * 1000)))
        solver.add(f)
        t0 = time.time()
        result = solver.check()
        if calllog.directory() is not None:
            calllog.record("extend", "z3", t0, seconds, len(f.sexpr()), str(result))
        if result != z3.sat:
            return None
        model = solver.model()
        values = {n: _python(model.eval(v, model_completion=True))
                  for n, v in q.variables.items()}
        args = dict(q.addresses)
        args.update({n: v for n, v in values.items() if n not in ("value", "blocks")})
        return Tx(q.sender, q.contract, (q.contract, q.proc), args, values.get("value", 0),
                  values.get("blocks", 0))
