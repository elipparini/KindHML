"""Exact checks of a property at a concrete state, by splitting its finite quantifiers
(DESIGN.md, Sect. 7.14).

At a state of the interpreter, the quantifiers of a property over finite types (addresses,
booleans, methods) range over values that the interpreter knows, and its subformulas without
modalities and without quantifiers over numbers are computed by the interpreter. Only the
parts with quantifiers over numbers (or over the arguments of calls) need a solver. `check`
evaluates the property in three values (True, False, None for undecided):

* a formula without modalities and without quantifiers over infinite types: the interpreter
  (`FormulaEvaluator`);
* connectives: their three-valued tables (Kleene), the right operand only when it decides;
* a quantifier over a finite type: each value in turn;
* a modality whose call is concrete (method constant, arguments computed): the interpreter
  runs the call, and the body is evaluated at the next state;
* any other subformula is a *leaf*. In its leading block of quantifiers of one kind, those
  over finite types are taken out and enumerated (∃x∃y.φ ⟺ ∃y∃x.φ, and so for ∀); a method
  variable that only names the method of modalities of one contract C ranges over the
  methods of C and one method of another contract (all such calls revert, so they are
  equivalent). In each case, a method variable becomes a constant in its calls with
  arguments, and a record used only by calls with constant methods becomes the parameters
  of their procedures (`expand_records`). A case may be decided by a witness of the bounded evaluation (exact
  runs of the interpreter on sampled values: only where nothing below the sampled
  quantifiers is sampled); otherwise it is encoded at the concrete state (its old(...) at
  the states before) and checked by z3 directly (`direct.py`).

Every step is an equivalence or a decision of a sound procedure, so `check` is True only if
the property holds at the state, and False only if it does not. A property whose methods are
variables gets one encoding with all methods as disjunctions, which is large: on
lending_amm_real_v3 Liquidation_attack_any (three modalities whose methods are variables,
3 users), 19 million characters, encoded in 40 s; with constant methods, each case is small,
and z3 decides it as it decides the properties whose methods are given."""

from __future__ import annotations

import time
from dataclasses import fields, is_dataclass, replace
from typing import Dict, List, Optional

from . import direct
from . import lustre as L
from . import lustre_subst
from . import syntax as S
from .concrete import state_literal
from .encode_trans import addr_const, proc_const
from .errors import KindHMLError
from .model import NULL
from .fuzz import _key
from .reference import FormulaEvaluator, State, Tx
from .robust import Budget, Robustness

FINITE = (S.ADDRESS, S.BOOL, S.METHOD)
# calls of the interpreter in the search of a witness of a leaf by the bounded evaluation: z3
# decides a leaf of lending_amm_real_v3 Liquidation_attack_any (three calls) in about 0.2 s,
# while the search with the cap of `robust.py` (4000 calls) took about 1.3 s per leaf
WITNESS_STEPS = 200
# decided leaves kept (`Splitter.known`): a state proposed again, or checked again later
# (`pending`), goes on where its last check stopped. On lending_amm_real_v3
# Liquidation_attack_any, a counterexample state needs about 44 s (126 leaves), and the walks
# proposed the same state 3 times late in fuzz windows, with 14, 7 and 3 s (2026-12-18)
KNOWN_MAX = 100_000
_ERRORS = (ZeroDivisionError, KeyError, TypeError, ValueError, OverflowError)


class _Timeout(Exception):
    pass


def _state_key(st: State) -> str:
    """The values of st that a formula may read (`fuzz._key` with the block number, the
    construction flags, the revert flag and the offsets of the sums of a free state)."""
    return (f"{_key(st)}|{st.block_num}|{st.revert}|{sorted(st.constructed.items())}"
            f"|{sorted(st.sum_offsets.items(), key=repr)}")


def _finite(t) -> bool:
    return t in FINITE


def _children(e) -> List[S.Expr]:
    if not is_dataclass(e):
        return []
    out = []
    for f in fields(e):
        v = getattr(e, f.name)
        for x in (v if isinstance(v, tuple) else (v,)):
            if isinstance(x, S.Expr):
                out.append(x)
    return out


def _symbolic(e: S.Expr) -> bool:
    """Whether e has a modality or a quantifier over an infinite type (numbers, arguments)."""
    if isinstance(e, S.Modal) or isinstance(e, S.Quant) and not _finite(e.type):
        return True
    return any(_symbolic(x) for x in _children(e))


def _sampled(e: S.Expr) -> bool:
    """Whether the bounded evaluation of e samples: a quantifier over an infinite type, or a
    modality h() whose parameters are quantified."""
    if isinstance(e, S.Quant) and not _finite(e.type):
        return True
    if isinstance(e, S.Modal) and not isinstance(e.proc, S.ProcConst) and not e.args:
        return True
    return any(_sampled(x) for x in _children(e))


def substitute(e: S.Expr, name: str, value: S.Expr) -> S.Expr:
    """e with its free occurrences of the quantified variable `name` replaced by `value`."""
    if isinstance(e, S.QVar):
        return value if e.name == name else e
    if isinstance(e, S.Quant) and e.var == name or not is_dataclass(e):
        return e                        # shadowed, or not an expression
    changes = {}
    for f in fields(e):
        v = getattr(e, f.name)
        if isinstance(v, S.Expr):
            w = substitute(v, name, value)
            if w is not v:
                changes[f.name] = w
        elif isinstance(v, tuple) and any(isinstance(x, S.Expr) for x in v):
            w = tuple(substitute(x, name, value) if isinstance(x, S.Expr) else x for x in v)
            if any(a is not b for a, b in zip(w, v)):
                changes[f.name] = w
    return replace(e, **changes) if changes else e


def substitute_calls(e: S.Expr, name: str, value: S.Expr) -> S.Expr:
    """e with the method variable `name` replaced by `value` (a procedure) where it names the
    procedure of a call with arguments; its other occurrences (a comparison) are kept, and
    are read from the environment."""
    if isinstance(e, S.Quant) and e.var == name or isinstance(e, S.QVar) \
            or not is_dataclass(e):
        return e
    changes = {}
    if isinstance(e, S.Modal) and isinstance(e.proc, S.QVar) and e.proc.name == name \
            and e.args:
        changes["proc"] = value
    for f in fields(e):
        if f.name in changes:
            continue
        v = getattr(e, f.name)
        if isinstance(v, S.Expr):
            w = substitute_calls(v, name, value)
            if w is not v:
                changes[f.name] = w
        elif isinstance(v, tuple) and any(isinstance(x, S.Expr) for x in v):
            w = tuple(substitute_calls(x, name, value) if isinstance(x, S.Expr) else x
                      for x in v)
            if any(a is not b for a, b in zip(w, v)):
                changes[f.name] = w
    return replace(e, **changes) if changes else e


def method_uses(e: S.Expr, name: str) -> List[Optional[str]]:
    """The uses of the method variable `name` in e: the contract of each modality that calls
    it with an argument record; None for any other use (a call h() whose parameters are
    quantified, a comparison, ...)."""
    out: List[Optional[str]] = []

    def walk(x):
        if isinstance(x, S.Quant) and x.var == name:
            return
        if isinstance(x, S.Modal) and isinstance(x.proc, S.QVar) and x.proc.name == name:
            out.append(x.contract if x.args else None)
            for y in _children(x):
                if y is not x.proc:
                    walk(y)
            return
        if isinstance(x, S.QVar) and x.name == name:
            out.append(None)
            return
        for y in _children(x):
            walk(y)
    walk(e)
    return out


def _record_uses(e: S.Expr, name: str, out: set) -> bool:
    """The procedures (contract, name) of the modalities of e whose argument is the record
    variable `name`, added to `out`; False if the variable has another use (the argument of
    a call whose method is a variable, ...)."""
    if isinstance(e, S.Quant) and e.var == name:
        return True
    if isinstance(e, S.Modal) and len(e.args) == 1 and isinstance(e.args[0], S.QVar) \
            and e.args[0].name == name:
        if not isinstance(e.proc, S.ProcConst):
            return False
        out.add((e.proc.contract, e.proc.proc))
        return all(_record_uses(x, name, out) for x in _children(e) if x is not e.args[0])
    if isinstance(e, S.QVar) and e.name == name:
        return False
    return all(_record_uses(x, name, out) for x in _children(e))


def _with_params(e: S.Expr, name: str, args: Dict[tuple, tuple]) -> S.Expr:
    """e with the modalities whose argument is the record variable `name` given the
    arguments of their procedure, `args[(contract, procedure)]`."""
    if isinstance(e, S.Quant) and e.var == name or not is_dataclass(e):
        return e
    if isinstance(e, S.Modal) and len(e.args) == 1 and isinstance(e.args[0], S.QVar) \
            and e.args[0].name == name:
        return replace(e, args=args[(e.proc.contract, e.proc.proc)],
                       sender=_with_params(e.sender, name, args),
                       value=_with_params(e.value, name, args),
                       blocks=_with_params(e.blocks, name, args),
                       body=_with_params(e.body, name, args))
    changes = {}
    for f in fields(e):
        v = getattr(e, f.name)
        if isinstance(v, S.Expr):
            w = _with_params(v, name, args)
            if w is not v:
                changes[f.name] = w
        elif isinstance(v, tuple) and any(isinstance(x, S.Expr) for x in v):
            w = tuple(_with_params(x, name, args) if isinstance(x, S.Expr) else x for x in v)
            if any(a is not b for a, b in zip(w, v)):
                changes[f.name] = w
    return replace(e, **changes) if changes else e


def expand_records(e: S.Expr, system) -> S.Expr:
    """e with, in its leading quantifiers, each one over argument records whose variable is
    only the argument of calls to constant procedures replaced by quantifiers of the same
    kind over the parameters of these procedures, which each call then takes for its own:
    a record holds the parameters of each procedure apart, and the transition reads only
    those of the procedure called, so this is an equivalence. A record variable without use
    loses its quantifier. (Universal ones too: on lending_simple_real
    Health_non_interference, forall f . forall args . ..., every case was left to the
    encoder, which takes a record only as the argument of a call whose method is a
    variable. A record shared by calls to several procedures too: on lending_amm_real
    No_theft, Tokens.f(args), AMM.g(args) and Lending.h(args), 1720 of 1738 cases were left
    undecided so, 2026-12-18.)"""
    if not isinstance(e, S.Quant):
        return e
    body = expand_records(e.body, system)
    procs: set = set()
    if e.type != S.ARGS or not _record_uses(body, e.var, procs):
        return e if body is e.body else replace(e, body=body)
    if not procs:
        return body
    single = len(procs) == 1
    args: Dict[tuple, tuple] = {}
    quants = []
    for c, p in sorted(procs):
        params = system.params_of(c, p)
        names = [f"{e.var}__{v.name}" if single else f"{e.var}__{c}_{p}__{v.name}"
                 for v in params]
        args[(c, p)] = tuple(S.QVar(n, v.type) for n, v in zip(names, params))
        quants += list(zip(params, args[(c, p)]))
    out = _with_params(body, e.var, args)
    for v, q in reversed(quants):
        out = S.Quant(e.kind, q.name, v.type, out)
    return out


class Splitter:
    """The exact checks at concrete states for one `Checks` (a number of users)."""

    def __init__(self, checks):
        self.checks = checks
        self.system = checks.enc.system
        self.ev = FormulaEvaluator(self.system, [0])
        self.rob = Robustness(self.system, step_cap=WITNESS_STEPS, seed="split")
        self.stats = {"leaves": 0, "witnesses": 0, "solver": 0, "undecided": 0}
        self.reasons: Dict[str, int] = {}     # why leaves were not encoded
        self.deadline = 0.0
        self._literals: Dict[int, tuple] = {}
        self.known: Dict[tuple, bool] = {}       # decided leaves, by states, leaf, values

    def check(self, prop: S.Property, st: State, seconds: float) -> Optional[bool]:
        """Whether the property holds at st (None: undecided within `seconds`)."""
        if not all(st.constructed.values()):
            return True                 # required only where all contracts are constructed
        self.deadline = time.time() + seconds
        self._literals = {}
        try:
            return self._eval(prop.formula, [st], {}, {})
        except _Timeout:
            return None

    # ------------------------------------------------------------------ evaluation

    def _values(self, q: S.Quant, body: S.Expr) -> list:
        """The values of the finite quantifier q over `body`. A method variable that only
        names the method of calls to one contract C ranges over the methods of C and one
        method of another contract: the calls to C with the others revert, whatever their
        arguments, so they are equivalent (the one with the fewest parameters of finite
        types, which would be enumerated though they do not matter)."""
        if q.type == S.ADDRESS:
            return [a for a in self.system.addresses if a != NULL or q.nullable]
        if q.type == S.BOOL:
            return [False, True]
        values = [(c.name, p.name) for c, p in self.system.methods if p.name != S.CONSTRUCTOR]
        uses = method_uses(body, q.var)
        if uses and None not in uses and len(set(uses)) == 1:
            own = [v for v in values if v[0] == uses[0]]
            other = sorted((v for v in values if v[0] != uses[0]), key=lambda v: sum(
                _finite(x.type) for x in self.system.params_of(*v)))
            values = own + other[:1]
        return values

    def _bind(self, q: S.Quant, v, body: S.Expr, env: dict, lenv: dict):
        """The body of q with its variable bound to v in the environments of both evaluations
        (interpreter, encoding); a method variable becomes a constant in its calls with
        arguments, so that their modalities encode one procedure and their records become
        parameters (`expand_records`), and everywhere if it has no other use. (With a
        comparison, f == Lending.deposit0 || ..., in lending_simple_real Net_worth_preserved,
        the calls kept the variable, and 54 of 270 cases were left undecided: the encoder
        takes no parameter of type address in a record, 2026-12-18.)"""
        if q.type == S.METHOD:
            pc = S.ProcConst(v[0], v[1])
            body = (substitute(body, q.var, pc) if None not in method_uses(body, q.var)
                    else substitute_calls(body, q.var, pc))
            lv = L.Var(proc_const(v[0], v[1]))
        elif q.type == S.ADDRESS:
            lv = L.Var(addr_const(v))
        else:
            lv = L.Bool(v)
        return body, {**env, q.var: v}, {**lenv, q.var: lv}

    def _eval(self, e: S.Expr, seq: List[State], env: dict, lenv: dict) -> Optional[bool]:
        if time.time() > self.deadline:
            raise _Timeout()
        if not _symbolic(e):
            try:
                return bool(self.ev.eval(e, seq, env))
            except _ERRORS:
                return None             # unspecified values (unguarded division)
        if isinstance(e, S.UnOp) and e.op == "!":
            r = self._eval(e.arg, seq, env, lenv)
            return None if r is None else not r
        if isinstance(e, S.BinOp) and e.op in ("&&", "||", "->"):
            a = self._eval(e.left, seq, env, lenv)
            if e.op == "->":
                a = None if a is None else not a        # ¬A ∨ B
            if a is (e.op != "&&"):
                return a                # decided by the left operand
            b = self._eval(e.right, seq, env, lenv)
            if e.op == "&&":
                return False if b is False else (True if a and b else None)
            return True if b is True else (False if a is False and b is False else None)
        if isinstance(e, S.Quant) and _finite(e.type) and e.kind == "exists":
            return self._leaf(e, seq, env, lenv)
        if isinstance(e, S.Quant) and _finite(e.type):
            undecided = False
            for v in self._values(e, e.body):
                body, env2, lenv2 = self._bind(e, v, e.body, env, lenv)
                r = self._eval(body, seq, env2, lenv2)
                if r is None:
                    undecided = True
                elif r is (e.kind == "exists"):
                    return r
            return None if undecided else e.kind == "forall"
        if isinstance(e, S.Modal) and isinstance(e.proc, S.ProcConst) \
                and not any(_symbolic(a) for a in e.args):
            nxt = self._step(e, seq, env)
            if nxt is not None:
                return self._eval(e.body, [nxt] + seq, env, lenv)
        return self._leaf(e, seq, env, lenv)

    def _step(self, e: S.Modal, seq, env) -> Optional[State]:
        """The next state of a modality whose call is concrete, by the interpreter; None if
        its arguments are not all given (an argument record bound in the leaf)."""
        params = self.system.params_of(e.proc.contract, e.proc.proc)
        if len(params) != len(e.args) or any(
                isinstance(a, S.QVar) and a.type == S.ARGS for a in e.args):
            return None
        ev = lambda x: self.ev.eval(x, seq, env)
        try:
            args = {v.name: ev(a) for v, a in zip(params, e.args)}
            tx = Tx(ev(e.sender), e.contract, (e.proc.contract, e.proc.proc), args,
                    ev(e.value), ev(e.blocks))
        except _ERRORS:
            return None
        return self.ev.interp.step(seq[0], tx)

    # ------------------------------------------------------------------ leaves

    def _leaf(self, e: S.Expr, seq, env, lenv) -> Optional[bool]:
        """A subformula with a modality or a quantifier over numbers: the quantifiers over
        finite types in its leading block (of quantifiers of one kind, which commute) are
        enumerated (the others keep their order), and each case is decided by `_case`. The
        encoding takes no quantifier over addresses: the parameter `to` of a transfer, a
        universal quantifier once its record is expanded (`expand_records`), left 72 of 360
        cases of lending_simple_real Net_worth_preserved undecided (2026-12-18). (Keeping the
        method of the last call as a disjunction in one case, 3 times fewer cases on
        lending_amm_real_v3 Liquidation_attack_any, made z3 much slower: 8 cases in 240 s,
        one undecided, against 126 cases in 41 s.)"""
        e = expand_records(e, self.system)
        kind = e.kind if isinstance(e, S.Quant) else None
        prefix: List[S.Quant] = []
        body = e
        while isinstance(body, S.Quant) and body.kind == kind:
            prefix.append(body)
            body = body.body
        finite = [q for q in prefix if _finite(q.type)]
        if not finite:
            return self._case(e, seq, env, lenv)
        for q in reversed([q for q in prefix if not _finite(q.type)]):
            body = replace(q, body=body)
        undecided = False
        for b, env2, lenv2 in self._cases(finite, body, env, lenv):
            r = self._eval(b, seq, env2, lenv2)
            if r is (kind == "exists"):
                return r                # a witness (exists) or a counterexample (forall)
            undecided = undecided or r is None
        return None if undecided else kind == "forall"

    def _cases(self, finite: List[S.Quant], body: S.Expr, env, lenv):
        """The bodies of the enumerated quantifiers `finite`, each with its environments."""
        if not finite:
            yield expand_records(body, self.system), env, lenv
            return
        q, more = finite[0], finite[1:]
        for v in self._values(q, body):
            b, env2, lenv2 = self._bind(q, v, body, env, lenv)
            yield from self._cases(more, b, env2, lenv2)

    def _case(self, e: S.Expr, seq, env, lenv) -> Optional[bool]:
        """A leaf: a witness of the bounded evaluation if it decides (an existential leaf
        found true, or a universal one found false, with nothing sampled below its
        quantifiers), else z3 on its encoding at the concrete states."""
        self.stats["leaves"] += 1
        key = (tuple(_state_key(st) for st in seq), e, tuple(sorted(env.items(), key=repr)))
        if key in self.known:
            return self.known[key]
        r = self._decide(e, seq, env, lenv)
        if r is not None:
            if len(self.known) >= KNOWN_MAX:
                self.known.clear()
            self.known[key] = r
        return r

    def _decide(self, e: S.Expr, seq, env, lenv) -> Optional[bool]:
        kind, body = None, e
        while isinstance(body, S.Quant) and kind in (None, body.kind):
            kind, body = body.kind, body.body
        if kind is not None and not _sampled(body):
            try:
                r = self.rob.rho(e, seq, dict(env))
                if kind == "exists" and r > 0 or kind == "forall" and r < 0:
                    self.stats["witnesses"] += 1
                    return r > 0
            except (Budget,) + _ERRORS:
                pass
        if self.deadline - time.time() <= 0.5:
            raise _Timeout()
        saved = lustre_subst.DEADLINE
        lustre_subst.DEADLINE = min(saved or float("inf"), self.deadline)
        try:
            states = [self._literal(st) for st in reversed(seq)]
            query = self.checks.concrete_part(e, states, lenv)
        except (direct.NotApplicable, KindHMLError, RecursionError, KeyError) as x:
            self.stats["undecided"] += 1
            self.reasons[f"{type(x).__name__}: {str(x)[:60]}"] = \
                self.reasons.get(f"{type(x).__name__}: {str(x)[:60]}", 0) + 1
            return None
        finally:
            lustre_subst.DEADLINE = saved
        self.stats["solver"] += 1
        answer = query.run(max(0.5, self.deadline - time.time()))
        if answer.status in ("valid", "invalid"):
            return answer.status == "valid"
        self.stats["undecided"] += 1
        self.reasons[f"z3: {answer.note[:60]}"] = self.reasons.get(f"z3: {answer.note[:60]}", 0) + 1
        return None

    def _literal(self, st: State) -> L.LExpr:
        k = id(st)
        if k not in self._literals:
            self._literals[k] = (st, state_literal(st, self.system, self.checks.enc))
        return self._literals[k][1]
