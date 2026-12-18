"""Robustness of formulae and a local search on traces guided by it (DESIGN.md, Sect. 7.13).

Robustness (`Robustness.rho`) is a quantitative semantics of the bounded evaluation
(`reference.FormulaEvaluator`), as in the falsification of temporal logics (Fainekos and Pappas,
2009): a number whose sign is the truth value of the formula at a state (positive: true,
negative: false, never 0), and whose size says how far it is from changing:
* a comparison of numbers x op y: |x - y| / max(1, |x|, |y|) (plus EPS), with the sign of its
  truth value;
* ! : the opposite; && : the least; || : the largest; A -> B : max(-rho(A), rho(B));
* forall: the least over the domain; exists: the largest;
* a modality: the robustness of its body after the call, run by the interpreter (a reverted
  call gives the reverted state, as in `FormulaEvaluator.modal`); with several argument
  choices, the largest;
* other formulae (is_EOA, booleans): 1 or -1.
Quantifiers over numbers range over a sample of `K` values made from the positive numbers of
the state (`Fuzzer.pool`) times 10^-3 .. 10, spread over their range (`Robustness.numbers`),
instead of the small domain of the bounded evaluation (-1 .. 3): the amounts that matter in a
call are those of the state (a swap moves a price by a fraction of the reserves).

The local search (`LocalSearch`) is a hill climbing with restarts on traces: an initial state
and its calls, constructors included (`fuzz.Trace`). The objective of a state is the pair
(distance to the premise of the property, `extend._PremiseDistance`; robustness of the
property), compared lexicographically: inside the premise, the search lowers the robustness of
the property. The moves change any call of the trace, not only its end: append a random call,
insert one, remove one, change one numeric argument (redrawn, halved, doubled, times 10^k), or
scale every amount of the calls of one sender, and its initial balance, by 10^k; the trace is
then replayed by the interpreter, and its reverted calls are left out, as in `Fuzzer.traces`.
The restarts start at the states of the premise found by the walks of the fuzz task
(`Completion.seeds`), mostly at those whose orders of magnitude were taken least: hill
climbing alone rarely reaches a narrow premise.

The states it proposes for an exact check: those where the robustness of the property is
negative (the bounded evaluation, with the sampled numbers, finds it false), and the best state
in the premise of each restart.

On lending_amm_real_v2 Liquidation_attack_exists (counterexamples only where the collateral of
the borrower is at most 0.4-4% of the reserve of the AMM), the walks towards the premise and
inside it reached about 15,000 states of the premise per minute, none of them a counterexample
with 2 users; the local search, restarting from them, reached counterexamples in 13-125 s, and
most of its proposals were counterexamples, by moves that scale the amounts of one user
(2026-12-18, runs/scratch-20261217/rob/LOG.md; found on this row). Without the moves on the
whole trace (appending calls only), it reached none in 180 s."""
from __future__ import annotations

import math
import random
import time
from collections import Counter
from fractions import Fraction
from typing import List, Optional, Tuple

from . import syntax as S
from .extend import _PremiseDistance, _reads
from .fuzz import INT_DOMAIN, MAX_STEPS, Fuzzer, Trace, _key, _number
from .reference import FormulaEvaluator, State, Tx

EPS = 1e-9
K = 12                  # values of a quantifier over numbers
STEP_CAP = 4000         # calls run by one evaluation of the robustness
MULTIPLIERS = (Fraction(1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 10), Fraction(1, 100),
               Fraction(1, 1000), Fraction(2), Fraction(10))
SCALES = (-3, -2, -1, 1, 2, 3)  # the powers of 10 of the moves that scale amounts
STALE = 50              # moves without improvement before a restart
ACCEPT_WORSE = 0.1      # probability of keeping a worse move
SEED_RESTARTS = 0.8     # probability that a restart starts at a seed, if any
NOVELTY_SAMPLE = 50     # seeds compared by the novelty of their orders of magnitude
_CMP = ("<", "<=", ">", ">=", "==", "!=")


class Budget(Exception):
    """An evaluation of the robustness ran more than its cap of calls."""


class Robustness(FormulaEvaluator):
    def __init__(self, system, k: int = K, step_cap: int = STEP_CAP, seed: str = "robust"):
        super().__init__(system, INT_DOMAIN, max_records=20, rnd=random.Random(seed))
        self.k, self.step_cap, self.steps = k, step_cap, 0

    def rho(self, e: S.Expr, seq, env=None) -> float:
        """The robustness of e at seq (head first); `Budget` after `step_cap` calls."""
        self.steps = 0
        return self._rho(e, seq, env or {})

    def negative(self, e: S.Expr, st: State) -> bool:
        """Whether the robustness of e at st is negative; True if it cannot tell (the cap of
        calls, unspecified values), so that an exact check decides."""
        try:
            return self.rho(e, [st]) < 0
        except (Budget, ZeroDivisionError, KeyError, TypeError, ValueError, OverflowError):
            return True

    def numbers(self, t: S.Type, st: State) -> list:
        """The values of a quantifier of type t at st: the positive numbers of st times
        MULTIPLIERS, at most K of them, evenly spaced in their sorted list."""
        pool = Fuzzer.pool(st)
        if not pool:
            return list(self.values(t))
        cands = set()
        for v in pool:
            for m in MULTIPLIERS:
                x = Fraction(v) * m
                if t == S.REAL:
                    cands.add(x)
                elif x >= 1:
                    cands.add(int(x))
        cands = sorted(cands)
        if len(cands) > self.k:
            idx = sorted({round(i * (len(cands) - 1) / (self.k - 1)) for i in range(self.k)})
            cands = [cands[i] for i in idx]
        return cands

    def _rho(self, e: S.Expr, seq, env) -> float:
        if isinstance(e, S.BinOp):
            op = e.op
            if op == "&&":
                a = self._rho(e.left, seq, env)
                return a if a < 0 else min(a, self._rho(e.right, seq, env))
            if op == "||":
                return max(self._rho(e.left, seq, env), self._rho(e.right, seq, env))
            if op == "->":
                a = self._rho(e.left, seq, env)
                return -a if a < 0 else max(-a, self._rho(e.right, seq, env))
            if op in _CMP:
                x, y = self.eval(e.left, seq, env), self.eval(e.right, seq, env)
                if _number(x) and _number(y):
                    holds = {"<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y,
                             "==": x == y, "!=": x != y}[op]
                    # exact, then bounded by 2: no overflow of floats with large fractions
                    m = float(Fraction(abs(x - y)) / max(1, abs(x), abs(y))) + EPS
                    return m if holds else -m
        if isinstance(e, S.UnOp) and e.op == "!":
            return -self._rho(e.arg, seq, env)
        if isinstance(e, S.Old):
            return self._rho(e.arg, seq[1:], env)
        if isinstance(e, S.Quant):
            if e.type == S.ARGS:
                domain = self.records(self.system.param_vars)
            elif e.type in (S.REAL, S.INT, S.UINT):
                domain = self.numbers(e.type, seq[0])
            else:
                domain = self.values(e.type)
            best = math.inf if e.kind == "forall" else -math.inf
            for v in domain:
                r = self._rho(e.body, seq, {**env, e.var: v})
                if e.kind == "forall":
                    best = min(best, r)
                    if best < 0:
                        break           # false: the sign is decided (the least may be lower)
                else:
                    best = max(best, r)
            return best
        if isinstance(e, S.Modal):
            return self._modal(e, seq, env)
        return 1.0 if self.eval(e, seq, env) else -1.0

    def _modal(self, e: S.Modal, seq, env) -> float:
        st = seq[0]
        ev = lambda x: self.eval(x, seq, env)
        sender, value = ev(e.sender), ev(e.value)
        method = ev(e.proc)
        params = self.system.params_of(*method)
        if isinstance(e.proc, S.ProcConst):
            choices = [{v.name: ev(a) for v, a in zip(params, e.args)}]
        elif e.args:
            record = env[e.args[0].name]
            choices = [{v.name: record[(v.contract, v.proc, v.name)] for v in params}]
        else:
            choices = [{k[2]: x for k, x in r.items()} for r in self.records(params)]
        blocks = ev(e.blocks)
        best = -math.inf
        for args in choices:
            self.steps += 1
            if self.steps > self.step_cap:
                raise Budget()
            nxt = self.interp.step(st, Tx(sender, e.contract, method, args, value, blocks))
            best = max(best, self._rho(e.body, [nxt] + list(seq), env))
        return best


def _scale(v, f: Fraction, t):
    """v times f, as a value of type t (None: not a number)."""
    if t == S.REAL:
        return Fraction(v) * f
    if t in (S.INT, S.UINT):
        x = int(Fraction(v) * f)
        return max(x, 0) if t == S.UINT else x
    return None


def _magnitude(v):
    """The order of magnitude of a number (the floor of its log10, about), or the value of a
    boolean or an address."""
    if isinstance(v, (bool, str)):
        return v
    if v == 0:
        return "0"
    v = abs(Fraction(v))
    return len(str(v.numerator)) - len(str(v.denominator))


class LocalSearch:
    """See the module docstring. `run(seconds)` makes moves; it returns the states proposed for
    an exact check (trace, state, why)."""

    def __init__(self, fuzzer: Fuzzer, prop: S.Property, goal: Optional[S.Expr], seeds=None, *,
                 guided: bool = True, mutations: bool = True, novelty: bool = True,
                 stream: str = "local", observe=None):
        self.fz, self.system, self.prop = fuzzer, fuzzer.system, prop
        self.guided, self.mutations, self.novelty = guided, mutations, novelty
        self.stream, self.observe = stream, observe
        # the states of the premise found by the walks: (trace, state), with the trace a
        # `fuzz.Trace` (it knows its initial state)
        self.seeds = seeds
        self.rob = Robustness(self.system)
        self.toward = (_PremiseDistance(goal, FormulaEvaluator(self.system, INT_DOMAIN))
                       if goal is not None else None)
        self.rnd = random.Random(f"{fuzzer.seed}:{stream}")
        self.methods = [(c, p) for c, p in self.system.methods if p.name != S.CONSTRUCTOR]
        self.procs = {(c.name, p.name): p for c, p in self.system.methods}
        self.amount_type = self.system.program.balance_type
        self.read, self.read_balance = _reads(prop.formula)
        self.max_calls = len(self.system.contracts) + 4 * MAX_STEPS
        self.cur = None                 # (st0, calls, state, objective)
        self.best = None                # (objective, calls, state): the best since the restart
        self.stale = 0                  # moves since the best improved
        self.taken: Counter = Counter()  # orders of magnitude of the restarts
        self.archive: List[tuple] = []  # states of the premise (st0, calls, state, objective)
        self.archived: set = set()
        self.proposed: set = set()
        self.proposals: List[Tuple[Trace, State, str]] = []
        self.stats: Counter = Counter()
        self.restarts = 0

    def objective(self, st: State) -> Tuple[float, float]:
        dp = self.toward(st) if self.toward is not None else 0.0
        if dp > 0 or not self.guided:
            return (dp, 0.0)
        try:
            return (0.0, self.rob.rho(self.prop.formula, [st]))
        except (Budget, ZeroDivisionError, KeyError, TypeError, ValueError, OverflowError):
            self.stats["unevaluated"] += 1
        return (0.0, 0.0)

    def magnitudes(self, st: State) -> tuple:
        """The orders of magnitude of the values that the property reads at st."""
        out = []
        for k in self.read:
            v = st.fields[k]
            out += ([_magnitude(v[a]) for a in sorted(v)] if isinstance(v, dict)
                    else [_magnitude(v)])
        if self.read_balance:
            out += [_magnitude(st.balance[a]) for a in sorted(st.balance)]
        return tuple(out)

    # ---------------------------------------------------------------- traces

    def replay(self, st0: State, calls: List[Tx]) -> Tuple[Trace, State]:
        st, kept = st0, Trace()
        kept.st0 = st0
        for tx in calls:
            nxt = self.fz.interp.step(st, tx)
            if nxt.revert:
                continue
            kept.append(tx)
            st = nxt
        return kept, st

    def _fresh(self):
        """The best state of a new random trace (objective), with its trace, or None."""
        best = None
        for calls, st in self.fz.traces(self.stream):
            if not all(st.constructed.values()):
                continue
            o = self.objective(st)
            self._seen(calls.st0, calls, st, o)
            if best is None or o < best[3]:
                best = (calls.st0, calls, st, o)
        self.fz.rnd = self.rnd          # the moves draw from the generator of the search
        self.fz._scaled = False         # (magnitudes: the moves that scale amounts)
        return best

    def _seed(self):
        usable = [x for x in (self.seeds or ()) if getattr(x[0], "st0", None) is not None]
        if not usable or self.rnd.random() >= SEED_RESTARTS:
            return None
        if self.novelty:
            sample = [usable[self.rnd.randrange(len(usable))] for _ in range(NOVELTY_SAMPLE)]
            calls, st = min(sample, key=lambda x: self.taken[self.magnitudes(x[1])])
        else:
            calls, st = usable[self.rnd.randrange(len(usable))]
        self.taken[self.magnitudes(st)] += 1
        self.stats["restart_seed"] += 1
        return (calls.st0, calls, st, self.objective(st))

    def _restart(self) -> None:
        if self.best is not None and self.best[0][0] == 0:
            self._propose(self.best[1], self.best[2], "best")
        self.restarts += 1
        start = self._seed()
        if start is None and self.novelty and self.archive and self.rnd.random() < 0.5:
            least = min(self.taken[self.magnitudes(a[2])] for a in self.archive)
            pick = [a for a in self.archive if self.taken[self.magnitudes(a[2])] == least]
            start = pick[self.rnd.randrange(len(pick))]
            self.taken[self.magnitudes(start[2])] += 1
            self.stats["restart_archive"] += 1
        while start is None:
            start = self._fresh()
            self.stats["restart_fresh"] += 1
        self.cur = start
        self.best = (start[3], start[1], start[2])
        self.stale = 0

    # ---------------------------------------------------------------- moves

    def _numeric(self, tx: Tx) -> List[Tuple[str, object]]:
        p = self.procs[tx.method]
        out = [(x.name, x.type) for x in p.params if x.type in (S.REAL, S.INT, S.UINT)]
        if p.payable:
            out.append(("$value", self.amount_type))
        return out

    @staticmethod
    def _get(tx: Tx, name: str):
        return tx.value if name == "$value" else tx.args[name]

    @staticmethod
    def _set(tx: Tx, name: str, v) -> Tx:
        if name == "$value":
            return Tx(tx.sender, tx.contract, tx.method, dict(tx.args), v, tx.blocks)
        return Tx(tx.sender, tx.contract, tx.method, {**tx.args, name: v}, tx.value, tx.blocks)

    def move(self, st0: State, calls: List[Tx], st: State) -> Tuple[str, State, List[Tx]]:
        """A random move from the trace (st0, calls) that reaches st: its kind, and the new
        initial state and calls (not replayed)."""
        r = self.rnd
        kind = r.choice(["append", "insert", "remove", "arg", "arg", "scale"]
                        if self.mutations else ["append"])
        calls = list(calls)
        body = [i for i, tx in enumerate(calls) if tx.method[1] != S.CONSTRUCTOR]
        if kind == "remove" and not body:
            kind = "append"
        if kind == "append":
            calls.append(self.fz.transaction(*r.choice(self.methods), st))
        elif kind == "insert":
            i = r.randint(body[0] if body else len(calls), len(calls))
            _, before = self.replay(st0, calls[:i])
            calls.insert(i, self.fz.transaction(*r.choice(self.methods), before))
        elif kind == "remove":
            del calls[r.choice(body)]
        elif kind == "arg":
            options = [(i, n, t) for i, tx in enumerate(calls) for n, t in self._numeric(tx)]
            if not options:
                return "none", st0, calls
            i, n, t = r.choice(options)
            how = r.choice(["redraw", "half", "double", "power"])
            if how == "redraw":
                _, before = self.replay(st0, calls[:i])
                v = self.fz.number(t, Fuzzer.pool(before))
            else:
                f = {"half": Fraction(1, 2), "double": Fraction(2),
                     "power": Fraction(10) ** r.choice(SCALES)}[how]
                v = _scale(self._get(calls[i], n), f, t)
            calls[i] = self._set(calls[i], n, v)
            kind = f"arg_{how}"
        else:                           # scale: every amount of one sender
            u = r.choice(sorted({tx.sender for tx in calls}))
            f = Fraction(10) ** r.choice(SCALES)
            for i, tx in enumerate(calls):
                if tx.sender == u:
                    for n, t in self._numeric(tx):
                        tx = self._set(tx, n, _scale(self._get(tx, n), f, t))
                    calls[i] = tx
            if _number(st0.balance.get(u)):
                st0 = st0.copy()
                st0.balance[u] = _scale(st0.balance[u], f, self.amount_type)
        return kind, st0, calls

    def step(self) -> None:
        """One move, kept if it does not worsen the objective (else with ACCEPT_WORSE)."""
        if self.cur is None or self.stale >= STALE:
            self._restart()
        st0, calls, st, o = self.cur
        kind, st0, calls = self.move(st0, calls, st)
        self.stats[f"try_{kind}"] += 1
        calls, st = self.replay(st0, calls)
        if not all(st.constructed.values()) or len(calls) > self.max_calls:
            self.stale += 1
            return
        new = self.objective(st)
        self._seen(st0, calls, st, new)
        if new < self.best[0]:
            self.best = (new, calls, st)
            self.stale = 0
        else:
            self.stale += 1
        if new <= o or self.rnd.random() < ACCEPT_WORSE:
            self.cur = (st0, calls, st, new)
            self.stats[f"accept_{kind}"] += 1

    def _seen(self, st0: State, calls: Trace, st: State, o) -> None:
        if self.observe is not None:
            self.observe(calls, st, o)
        if o[0] == 0:
            k = _key(st)
            if self.novelty and k not in self.archived and len(self.archive) < 5000:
                self.archived.add(k)
                self.archive.append((st0, calls, st, o))
            if o[1] < 0:
                self._propose(calls, st, "negative")

    def _propose(self, calls: Trace, st: State, why: str) -> None:
        k = _key(st)
        if k not in self.proposed:
            self.proposed.add(k)
            self.proposals.append((calls, st, why))

    def run(self, seconds: float) -> List[Tuple[Trace, State, str]]:
        """Moves for `seconds`; the states proposed meanwhile."""
        end = time.time() + seconds
        self.fz.rnd, self.fz._scaled = self.rnd, False
        while time.time() < end:
            self.step()
        out, self.proposals = self.proposals, []
        return out
