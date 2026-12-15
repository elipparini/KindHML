"""Exact evaluation of a property at a concrete state of an integer program, by enumeration of
the arguments of its calls (step 5 of the techniques of 2026-12-14; DESIGN.md, Sect. 7.10).

The exact check of a candidate counterexample (`exact` in `verify.py`) asks whether the
property holds at a concrete state. z3 and Kind 2 leave it undecided when the property has
existentials over the integer arguments of calls (int Liquidation_attack_any: three calls,
amounts and slippage bounds existential). At a concrete state, such an existential is often
finite in effect:

* Lemma 0: a quantifier moves inside a modality that does not mention its variable, so each
  argument vector is quantified just before its call (`normalize`);
* Lemma 1: a run of the procedure with its numeric arguments as symbols (affine forms; any
  other value opaque) records the linear conjuncts of its requires; every call that does not
  revert satisfies them, so they may bound each argument (`_SymRun`);
* Lemma 2: an argument that only occurs as a whole side of comparisons that are conjuncts of
  requires (a slippage bound) can be replaced by one value that satisfies them: all such
  values reach the same state (`_GuardRun`, which checks this on each run);
* Lemma 3: a reverting call leaves the state with the flag set, the same for every argument
  vector; so `exists v . << s : C.p(v) >> psi` holds iff some vector of the finite set does
  not revert and reaches a state where psi holds, or psi holds at the flagged state and some
  call reverts (`Enumerator._call`).

The evaluation is three-valued: None ("unknown") where the enumeration does not apply (an
argument neither bounded nor a guard, a branch or an index on an argument), or exceeds its
limit of cases; the connectives and finite quantifiers combine the values as in Kleene's
logic, so an unknown instance of a universal does not hide a false one. The result trusts the
reference interpreter for the calls of the formula; the fuzzer already computes its states
with it. Switch `KINDHML_ENUM_EXACT` (0: off); limit of runs of the interpreter for each
outermost enumerated call `KINDHML_ENUM_CASES`.

Designed on the lending-amm rows (int Liquidation_attack_any); no property is used as a hint.
"""

from __future__ import annotations

import dataclasses
import itertools
import math
import os
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

from . import syntax as S
from .model import NULL, System
from .reference import FormulaEvaluator, Interpreter, Revert, State, Tx, divide

ENUM = os.environ.get("KINDHML_ENUM_EXACT", "1") != "0"
MAX_CASES = int(os.environ.get("KINDHML_ENUM_CASES", "100000"))
# the limit of the first, quick evaluation in the exact check (before z3 directly): about 40 ms
QUICK_CASES = 2000

_CMP = ("<", "<=", ">", ">=", "==", "!=")
_FLIP = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}
_ENUMERATED = (S.INT, S.UINT, S.ARGS)        # quantifiers over call arguments


class NotApplicable(Exception):
    """The enumeration does not apply to this property or state."""


class _Symbolic(Exception):
    """A value that depends on the symbols is used as a branch, an index or an amount."""


class _Misuse(Exception):
    """A guard parameter is used other than as a whole side of a conjunct of a require."""


class _Exhausted(Exception):
    """The limit of cases, or the deadline."""


# ------------------------------------------------------------------ symbolic values (Lemma 1)

class _OpaqueBool:
    """A condition on the symbols that is not recorded."""

    def __bool__(self):
        raise _Symbolic


OPAQUE_BOOL = _OpaqueBool()


class _Opaque:
    """A number that depends on the symbols other than affinely (a product of symbols, a
    division or a modulo involving them)."""

    def _num(self, *_):
        return self

    def _cmp(self, *_):
        return OPAQUE_BOOL

    __add__ = __radd__ = __sub__ = __rsub__ = __mul__ = __rmul__ = __neg__ = _num
    __lt__ = __le__ = __gt__ = __ge__ = __eq__ = __ne__ = _cmp

    def __bool__(self):
        raise _Symbolic

    def __hash__(self):
        raise _Symbolic


OPAQUE = _Opaque()


class Constraint:
    """d op 0, d an affine form."""
    __slots__ = ("d", "op")

    def __init__(self, d: "Aff", op: str):
        self.d, self.op = d, op

    def __bool__(self):
        raise _Symbolic


def _aff(c: int, k: Dict[str, int]):
    """c + sum k[z] z: an int if no coefficient is nonzero, else an Aff."""
    k = {z: a for z, a in k.items() if a}
    return Aff(c, k) if k else c


def _compare(a, b, op: str):
    """a op b for numbers, symbolic or not."""
    d = a - b
    if d is OPAQUE:
        return OPAQUE_BOOL
    if isinstance(d, Aff):
        return Constraint(d, op)
    return {"<": d < 0, "<=": d <= 0, ">": d > 0, ">=": d >= 0, "==": d == 0, "!=": d != 0}[op]


class Aff:
    """An affine form c + sum k[z] z with integer coefficients, not all zero."""
    __slots__ = ("c", "k")

    def __init__(self, c: int, k: Dict[str, int]):
        self.c, self.k = c, k

    @staticmethod
    def _lin(o):
        if isinstance(o, Aff):
            return o.c, o.k
        if isinstance(o, int) and not isinstance(o, bool):
            return o, {}
        return None

    def __add__(self, o):
        lo = self._lin(o)
        if lo is None:
            return OPAQUE if o is OPAQUE else NotImplemented
        k = dict(self.k)
        for z, a in lo[1].items():
            k[z] = k.get(z, 0) + a
        return _aff(self.c + lo[0], k)

    __radd__ = __add__

    def __neg__(self):
        return Aff(-self.c, {z: -a for z, a in self.k.items()})

    def __sub__(self, o):
        lo = self._lin(o)
        if lo is None:
            return OPAQUE if o is OPAQUE else NotImplemented
        return self + _aff(-lo[0], {z: -a for z, a in lo[1].items()})

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, int) and not isinstance(o, bool):
            return _aff(self.c * o, {z: a * o for z, a in self.k.items()})
        if isinstance(o, Aff) or o is OPAQUE:
            return OPAQUE
        return NotImplemented

    __rmul__ = __mul__

    def __lt__(self, o):
        return _compare(self, o, "<")

    def __le__(self, o):
        return _compare(self, o, "<=")

    def __gt__(self, o):
        return _compare(self, o, ">")

    def __ge__(self, o):
        return _compare(self, o, ">=")

    def __eq__(self, o):
        return _compare(self, o, "==")

    def __ne__(self, o):
        return _compare(self, o, "!=")

    def __bool__(self):
        raise _Symbolic

    def __hash__(self):
        raise _Symbolic


def _symbolic(v) -> bool:
    return isinstance(v, Aff) or v is OPAQUE


def _conjuncts(e: S.Expr) -> List[S.Expr]:
    """The top-level conjuncts of a condition."""
    if isinstance(e, S.BinOp) and e.op == "&&":
        return _conjuncts(e.left) + _conjuncts(e.right)
    return [e]


class _SymRun(Interpreter):
    """A run with symbolic numeric arguments (Lemma 1): it records the linear constraints of
    the conjuncts of the requires, and of the implicit requires (uint values nonnegative).
    It raises Revert if every call reverts (a condition without symbols fails), and
    _Symbolic if a branch, an index, an address or an amount of ether depends on a symbol."""

    def __init__(self, system: System):
        super().__init__(system)
        self.constraints: List[Constraint] = []

    def negative(self, v) -> bool:
        if isinstance(v, Aff):
            self.constraints.append(Constraint(v, ">="))
            return False
        if v is OPAQUE:
            return False
        return v < 0

    def exec(self, s: S.Stmt, st: State, env) -> None:
        if isinstance(s, S.Require):
            # the expressions have no effects: a conjunct with symbols that is not linear is
            # left out (it only removes calls), and the others are recorded
            for leaf in _conjuncts(s.cond):
                try:
                    v = self.eval(leaf, st, env)
                except _Symbolic:
                    continue
                if isinstance(v, Constraint):
                    self.constraints.append(v)
                elif v is OPAQUE_BOOL:
                    continue
                elif not v:
                    raise Revert
            return
        super().exec(s, st, env)

    def eval(self, e: S.Expr, st: State, env):
        if isinstance(e, S.BinOp) and e.op in ("/", "%"):
            a, b = self.eval(e.left, st, env), self.eval(e.right, st, env)
            if _symbolic(b):
                return OPAQUE           # a zero divisor reverts the concrete call
            if b == 0:
                raise Revert
            if _symbolic(a):
                return OPAQUE
            return divide(e, a, b)
        return super().eval(e, st, env)


# ------------------------------------------------------------------ guard parameters (Lemma 2)

class _Guard:
    """The value of a guard parameter in a run: any use but a whole side of a conjunct of a
    require raises _Misuse."""
    __slots__ = ("name",)

    def __init__(self, name: str):
        self.name = name

    def _no(self, *_):
        raise _Misuse

    __add__ = __radd__ = __sub__ = __rsub__ = __mul__ = __rmul__ = __neg__ = _no
    __lt__ = __le__ = __gt__ = __ge__ = __eq__ = __ne__ = __bool__ = __hash__ = _no


class _GuardRun(Interpreter):
    """A concrete run in which the guard parameters are `_Guard` values: each conjunct
    y op t of a require (t concrete) is recorded as a constraint on y and passed."""

    def __init__(self, system: System):
        super().__init__(system)
        self.bounds: List[Tuple[str, str, int]] = []

    def negative(self, v) -> bool:
        if isinstance(v, _Guard):
            self.bounds.append((v.name, ">=", 0))
            return False
        return v < 0

    def exec(self, s: S.Stmt, st: State, env) -> None:
        if isinstance(s, S.Require):
            for leaf in _conjuncts(s.cond):
                if isinstance(leaf, S.BinOp) and leaf.op in _CMP:
                    a, b = self.eval(leaf.left, st, env), self.eval(leaf.right, st, env)
                    ga, gb = isinstance(a, _Guard), isinstance(b, _Guard)
                    if ga or gb:
                        y, op, t = (a, leaf.op, b) if ga else (b, _FLIP[leaf.op], a)
                        if not isinstance(t, int) or isinstance(t, bool):
                            raise _Misuse
                        self.bounds.append((y.name, op, t))
                        continue
                    ok = {"<": lambda: a < b, "<=": lambda: a <= b, ">": lambda: a > b,
                          ">=": lambda: a >= b, "==": lambda: a == b,
                          "!=": lambda: a != b}[leaf.op]()
                else:
                    ok = self.eval(leaf, st, env)
                if not ok:
                    raise Revert
            return
        super().exec(s, st, env)


def _no_guard(st: State) -> None:
    """A guard value stored in the state is a use other than in a require."""
    for v in itertools.chain(st.balance.values(), st.fields.values()):
        if isinstance(v, _Guard) or (isinstance(v, dict)
                                     and any(isinstance(x, _Guard) for x in v.values())):
            raise _Misuse


def _solve(bounds: List[Tuple[str, str, int]], name: str, low: Optional[int]
           ) -> Tuple[Optional[int], Optional[int]]:
    """A value of the guard parameter `name` that satisfies its constraints (None if there is
    none), and one of its domain that violates one (None if there is none)."""
    lo, hi, out = low, None, set()
    for y, op, t in bounds:
        if y != name:
            continue
        if op in (">=", ">", "=="):
            v = t + 1 if op == ">" else t
            lo = v if lo is None else max(lo, v)
        if op in ("<=", "<", "=="):
            v = t - 1 if op == "<" else t
            hi = v if hi is None else min(hi, v)
        if op == "!=":
            out.add(t)
    good = None
    if lo is not None or hi is None:
        v = lo if lo is not None else 0
        while v in out:
            v += 1
        good = v if hi is None or v <= hi else None
    else:
        v = hi
        while v in out:
            v -= 1
        good = v
    bad = None
    if lo is not None and (low is None or lo - 1 >= low) and lo != low:
        bad = lo - 1
    elif hi is not None:
        bad = hi + 1
    elif out:
        bad = next(iter(out))
    return good, bad


# ------------------------------------------------------------------ formulas (Lemma 0)

def free(e) -> frozenset:
    """The free variables of a formula or term."""
    if isinstance(e, S.QVar):
        return frozenset([e.name])
    if isinstance(e, S.Quant):
        return free(e.body) - {e.var}
    out = frozenset()
    if dataclasses.is_dataclass(e):
        for f in dataclasses.fields(e):
            v = getattr(e, f.name)
            if isinstance(v, S.Expr):
                out |= free(v)
            elif isinstance(v, tuple):
                for x in v:
                    if isinstance(x, S.Expr):
                        out |= free(x)
    return out


def _call_free(m: S.Modal) -> frozenset:
    out = free(m.sender) | free(m.proc) | free(m.value) | free(m.blocks)
    for a in m.args:
        out |= free(a)
    return out


def _push(q: S.Quant, body: S.Expr) -> S.Expr:
    """`q` with `body`, the quantifier moved as deep as it can go: inside a modality that does
    not mention its variable (Lemma 0), past a quantifier of the same kind, into the side of
    a conjunction, disjunction or implication (its conclusion) that mentions it; dropped if
    its variable does not occur. The last two need a domain that is not empty: not for a
    method (a program may have no procedure but its constructors)."""
    v = q.var
    nonempty = q.type != S.METHOD
    if nonempty and v not in free(body):
        return body
    if isinstance(body, S.Modal) and v not in _call_free(body):
        return dataclasses.replace(body, body=_push(q, body.body))
    if isinstance(body, S.Quant) and body.kind == q.kind and body.var != v:
        return dataclasses.replace(body, body=_push(q, body.body))
    if nonempty and isinstance(body, S.BinOp) and body.op in ("&&", "||", "->"):
        if v not in free(body.left):
            return dataclasses.replace(body, right=_push(q, body.right))
        if body.op != "->" and v not in free(body.right):
            return dataclasses.replace(body, left=_push(q, body.left))
    return dataclasses.replace(q, body=body)


def normalize(e: S.Expr) -> S.Expr:
    """The formula with every quantifier moved by `_push`."""
    if isinstance(e, S.Quant):
        return _push(e, normalize(e.body))
    if isinstance(e, S.Modal):
        return dataclasses.replace(e, body=normalize(e.body))
    if isinstance(e, S.BinOp) and e.op in ("&&", "||", "->"):
        return dataclasses.replace(e, left=normalize(e.left), right=normalize(e.right))
    if isinstance(e, S.UnOp) and e.op == "!":
        return dataclasses.replace(e, arg=normalize(e.arg))
    return e


def _has_formula(e) -> bool:
    """e contains a quantifier or a modality."""
    if isinstance(e, (S.Quant, S.Modal)):
        return True
    if dataclasses.is_dataclass(e):
        for f in dataclasses.fields(e):
            v = getattr(e, f.name)
            if isinstance(v, S.Expr) and _has_formula(v):
                return True
            if isinstance(v, tuple) and any(isinstance(x, S.Expr) and _has_formula(x)
                                            for x in v):
                return True
    return False


def _block(q: S.Quant) -> Tuple[List[S.Quant], S.Expr]:
    """The quantifiers of the same kind from q down, and the formula below them."""
    qs, body = [q], q.body
    while isinstance(body, S.Quant) and body.kind == q.kind:
        qs.append(body)
        body = body.body
    return qs, body


def _arg_vars(m: S.Modal, qs: List[S.Quant]) -> Dict[str, Optional[int]]:
    """The enumerated variables of a block over its modality: name -> position of its argument
    (None for a calldataargs record). Raises NotApplicable unless each occurs only as one
    whole argument."""
    out: Dict[str, Optional[int]] = {}
    for q in qs:
        if q.type not in _ENUMERATED:
            continue
        v = q.var
        if v in free(m.body) | free(m.sender) | free(m.proc) | free(m.value) | free(m.blocks):
            raise NotApplicable(f"{v} occurs outside the arguments of its call")
        if q.type == S.ARGS:
            if not (len(m.args) == 1 and isinstance(m.args[0], S.QVar)
                    and m.args[0].name == v):
                raise NotApplicable(f"{v} is not the arguments of its call")
            out[v] = None
            continue
        pos = [i for i, a in enumerate(m.args) if isinstance(a, S.QVar) and a.name == v]
        if len(pos) != 1 or any(v in free(a) for i, a in enumerate(m.args) if i != pos[0]):
            raise NotApplicable(f"{v} is not one whole argument of its call")
        if not isinstance(m.proc, S.ProcConst):
            raise NotApplicable(f"{v} is an argument of a method variable")
        out[v] = pos[0]
    return out


def _check(e: S.Expr) -> bool:
    """Raises NotApplicable if the (normalized) formula is not enumerable; true if it has a
    call whose arguments are enumerated."""
    if isinstance(e, S.Quant):
        if e.type == S.REAL:
            raise NotApplicable("a quantifier over reals")
        if e.type not in _ENUMERATED:
            return _check(e.body)
        qs, body = _block(e)
        if not isinstance(body, S.Modal):
            raise NotApplicable(f"{e.var} is not quantified just before its call")
        _arg_vars(body, qs)
        _check(body.body)
        return True
    if isinstance(e, S.Modal):
        if _has_formula(e.sender) or _has_formula(e.value) or _has_formula(e.blocks):
            raise NotApplicable("a formula in a call")
        if any(isinstance(a, S.QVar) and a.type == S.ARGS for a in e.args):
            raise NotApplicable("calldataargs not quantified just before the call")
        _check(e.body)
        return not e.args and isinstance(e.proc, S.QVar)        # h(): implicit
    if isinstance(e, S.BinOp) and e.op in ("&&", "||", "->"):
        a, b = _check(e.left), _check(e.right)
        return a or b
    if isinstance(e, S.UnOp) and e.op == "!":
        return _check(e.arg)
    if isinstance(e, S.Old):
        if _has_formula(e.arg):
            raise NotApplicable("old of a formula with a quantifier or a modality")
        return False
    if _has_formula(e):
        raise NotApplicable("a quantifier or a modality inside a term")
    return False


def _integer(program: S.Program) -> bool:
    """No real numbers in the program (the bounds of Lemma 1 are over the integers)."""
    if program.balance_type == S.REAL:
        return False
    found = []

    def visit(x):
        if x is S.REAL or isinstance(x, (S.RealLit, S.ToReal)):
            found.append(x)
            return
        if isinstance(x, S.Type):
            return
        if dataclasses.is_dataclass(x) and not isinstance(x, type):
            for f in dataclasses.fields(x):
                visit(getattr(x, f.name))
        elif isinstance(x, (tuple, list)):
            for y in x:
                visit(y)

    visit(program)
    return not found


def prepare(program: S.Program, prop: S.Property) -> Optional[S.Expr]:
    """The normalized formula of the property if the enumeration applies to it (integer
    program, enumerable formula with at least one enumerated call), else None."""
    if not ENUM or not _integer(program):
        return None
    f = normalize(prop.formula)
    try:
        return f if _check(f) else None
    except NotApplicable:
        return None


# ------------------------------------------------------------------ evaluation (Lemma 3)

class _Terms(FormulaEvaluator):
    """The terms of a formula; a division by zero (unspecified in the encoding) is not
    evaluated."""

    def eval(self, e: S.Expr, seq, env):
        if isinstance(e, (S.Quant, S.Modal)):
            raise NotApplicable("a formula inside a term")
        if isinstance(e, S.BinOp) and e.op in ("/", "%"):
            a, b = self.eval(e.left, seq, env), self.eval(e.right, seq, env)
            if b == 0:
                raise NotApplicable("a division by zero in the formula")
            return divide(e, a, b)
        return super().eval(e, seq, env)


def _not(r: Optional[bool]) -> Optional[bool]:
    return None if r is None else not r


def _bounds(constraints: List[Constraint], low0: Dict[str, int]
            ) -> Tuple[Dict[str, int], Dict[str, int], bool]:
    """The bounds of the symbols given by the constraints with one symbol (Lemma 1), with the
    lower bounds low0 (uint): (lower, upper, empty), empty if some interval is empty."""
    lo, hi = dict(low0), {}
    for c in constraints:
        if c.op == "!=" or len(c.d.k) != 1:
            continue
        (z, a), = c.d.k.items()
        r = Fraction(-c.d.c, a)                 # a z + c op 0  iff  z op' r
        op = c.op if a > 0 else _FLIP[c.op]
        up = {"<=": math.floor(r), "==": math.floor(r), "<": math.ceil(r) - 1}.get(op)
        down = {">=": math.ceil(r), "==": math.ceil(r), ">": math.floor(r) + 1}.get(op)
        if up is not None:
            hi[z] = up if z not in hi else min(hi[z], up)
        if down is not None:
            lo[z] = down if z not in lo else max(lo[z], down)
    empty = any(z in hi and lo[z] > hi[z] for z in lo)
    return lo, hi, empty


class Enumerator:
    """Three-valued evaluation of a normalized formula (`prepare`) at a sequence of states,
    head first."""

    def __init__(self, system: System, limit: int = MAX_CASES,
                 deadline: Optional[float] = None, total: Optional[int] = None):
        self.system = system
        self.terms = _Terms(system, [0])
        self.interp = Interpreter(system)
        self.limit, self.deadline = limit, deadline
        self.total = total                      # a limit of runs in all, if given
        self.cases = 0                          # runs of the interpreter
        self.end_cases: Optional[int] = None    # the limit of the current outermost call
        self.timed_out = False
        self.flagged: Dict[int, Tuple[State, State]] = {}      # id(state): (state, flagged)
        # the body of a call at a flagged state, which every reverting call reaches
        self.at_flagged: Dict[tuple, Tuple[State, Optional[bool]]] = {}
        self.free: Dict[int, Tuple[S.Expr, Tuple[str, ...]]] = {}

    # -------------------------------------------------------------- connectives

    def truth(self, e: S.Expr, seq, env) -> Optional[bool]:
        if isinstance(e, S.BoolLit):
            return e.value
        if isinstance(e, S.UnOp) and e.op == "!":
            return _not(self.truth(e.arg, seq, env))
        if isinstance(e, S.BinOp) and e.op in ("&&", "||", "->"):
            a = self.truth(e.left, seq, env)
            if e.op == "->":
                a = _not(a)                     # a -> b  iff  !a || b
            if e.op == "&&":
                if a is False:
                    return False
                b = self.truth(e.right, seq, env)
                if b is False:
                    return False
                return None if a is None or b is None else True
            if a is True:
                return True
            b = self.truth(e.right, seq, env)
            if b is True:
                return True
            return None if a is None or b is None else False
        if isinstance(e, S.Quant):
            if e.type in _ENUMERATED:
                return self._block(e, seq, env)
            return self._finite(e.kind, [e], e.body, seq, env)
        if isinstance(e, S.Modal):
            if not e.args and isinstance(e.proc, S.QVar):
                return self._call(e, {}, seq, env, False)      # h(): implicit arguments
            return self._step(e, seq, env)
        if isinstance(e, S.Old):
            if len(seq) < 2:
                raise NotApplicable("old before the first state")
            return self.truth(e.arg, seq[1:], env)
        return bool(self.terms.eval(e, seq, env))

    def _domain(self, q: S.Quant) -> list:
        if q.type == S.ADDRESS and q.nullable:
            return list(self.system.addresses)
        return self.terms.values(q.type)

    def _finite(self, kind: str, qs: List[S.Quant], body: S.Expr, seq, env) -> Optional[bool]:
        """The quantifiers qs (of the same kind, over finite domains) over body."""
        unknown = False
        stop = kind == "exists"             # the value that decides
        for vals in itertools.product(*(self._domain(q) for q in qs)):
            r = self.truth(body, seq, {**env, **{q.var: v for q, v in zip(qs, vals)}})
            if r is stop:
                return stop
            unknown |= r is None
        return None if unknown else not stop

    def _block(self, q: S.Quant, seq, env) -> Optional[bool]:
        """A block of quantifiers of the same kind over a call that has some of them as
        arguments; forall v . M psi  iff  not exists v . M not psi."""
        qs, m = _block(q)
        argvars = {v: (p, next(x.type for x in qs if x.var == v))
                   for v, p in _arg_vars(m, qs).items()}
        finite = [x for x in qs if x.type not in _ENUMERATED]
        neg = q.kind == "forall"

        def inner(env2):
            r = self._call(m, argvars, seq, env2, neg)
            return _not(r) if neg else r

        if not finite:
            return inner(env)
        unknown = False
        stop = q.kind == "exists"
        for vals in itertools.product(*(self._domain(x) for x in finite)):
            r = inner({**env, **{x.var: v for x, v in zip(finite, vals)}})
            if r is stop:
                return stop
            unknown |= r is None
        return None if unknown else not stop

    # -------------------------------------------------------------- calls

    def _count(self) -> None:
        self.cases += 1
        if self.end_cases is not None and self.cases > self.end_cases:
            raise _Exhausted
        if self.total is not None and self.cases > self.total:
            raise _Exhausted
        if self.deadline is not None and (self.cases & 63) == 0 \
                and time.time() > self.deadline:
            self.timed_out = True
            raise _Exhausted

    def _tx_parts(self, m: S.Modal, seq, env):
        ev = lambda x: self.terms.eval(x, seq, env)       # noqa: E731
        return ev(m.sender), ev(m.proc), ev(m.value), ev(m.blocks)

    def _step(self, m: S.Modal, seq, env) -> Optional[bool]:
        """A modality whose arguments are given."""
        sender, method, value, blocks = self._tx_parts(m, seq, env)
        params = self.system.params_of(*method)
        args = {v.name: self.terms.eval(a, seq, env) for v, a in zip(params, m.args)}
        self._count()
        nxt = self.interp.step(seq[0], Tx(sender, m.contract, method, args, value, blocks))
        return self.truth(m.body, [nxt] + list(seq), env)

    def _flag(self, st: State) -> State:
        """The flagged state that every reverting call from st reaches."""
        got = self.flagged.get(id(st))
        if got is None or got[0] is not st:
            fl = st.copy()
            fl.revert = True
            got = self.flagged[id(st)] = (st, fl)
        return got[1]

    def _free(self, e: S.Expr) -> Tuple[str, ...]:
        got = self.free.get(id(e))
        if got is None or got[0] is not e:
            got = self.free[id(e)] = (e, tuple(sorted(free(e))))
        return got[1]

    def _call(self, m: S.Modal, argvars: Dict[str, Tuple[Optional[int], S.Type]], seq, env,
              neg: bool) -> Optional[bool]:
        """exists v . << m(v) >> body (not body if neg), v the enumerated arguments (Lemma 3):
        None if the enumeration does not apply at this state; an outermost call has a limit
        of cases of its own."""
        outer = self.end_cases is None
        if outer:
            self.end_cases = self.cases + self.limit
        try:
            return self._call_in(m, argvars, seq, env, neg)
        except NotApplicable:
            return None
        except _Exhausted:
            if not outer:
                raise
            return None
        finally:
            if outer:
                self.end_cases = None

    def _run(self, interp: Interpreter, st: State, tx: Tx) -> State:
        """A run of the transaction from a copy of st; Revert if it reverts."""
        self._count()
        try:
            return interp.transaction(st.copy(), tx)
        except (Revert, _Symbolic, _Misuse):
            raise
        except Exception as exc:            # a value the symbolic run does not model
            raise NotApplicable(f"run: {exc!r}")

    def _call_in(self, m: S.Modal, argvars: Dict[str, Tuple[Optional[int], S.Type]], seq, env,
                 neg: bool) -> Optional[bool]:
        sender, method, value, blocks = self._tx_parts(m, seq, env)
        params = self.system.params_of(*method)
        st = seq[0]
        # the parameters enumerated: all of them for calldataargs or an implicit h(), else
        # those at the positions of the variables
        every = not argvars or any(p is None for p, _ in argvars.values())
        positions = {p for p, _ in argvars.values() if p is not None}
        fixed: Dict[str, object] = {}
        numeric, finite = [], []
        for i, v in enumerate(params):
            if every or i in positions:
                (numeric if v.type in (S.INT, S.UINT) else finite).append(v)
            else:
                fixed[v.name] = self.terms.eval(m.args[i], seq, env)
        # the lower bounds of the domains: a record (or h()) ranges over the types of the
        # parameters, a variable over its own type (an int variable may be negative for a
        # uint parameter: that call reverts)
        low0 = {v.name: 0 for v in numeric if every and v.type == S.UINT}
        for p, t in argvars.values():
            if p is not None and t == S.UINT:
                low0[params[p].name] = 0

        def holds(nxt: State) -> Optional[bool]:
            r = self.truth(m.body, [nxt] + list(seq), env)
            return _not(r) if neg else r

        unknown = False
        reverts = False             # some call is known to revert
        for fvals in itertools.product(*(self.terms.values(v.type, quantifier=False)
                                         for v in finite)):
            base = {**fixed, **{v.name: x for v, x in zip(finite, fvals)}}
            # Lemma 1: the bounds of the numeric parameters
            run = _SymRun(self.system)
            try:
                self._run(run, st, Tx(sender, m.contract, method,
                                      {**base, **{v.name: Aff(0, {v.name: 1})
                                                  for v in numeric}}, value, blocks))
            except Revert:
                reverts = True      # every call with these arguments reverts
                continue
            except _Symbolic:
                raise NotApplicable("an argument reaches a branch, an index or an amount")
            lo, hi, empty = _bounds(run.constraints, low0)
            if empty:
                reverts = True
                continue
            bounded = [v for v in numeric if v.name in lo and v.name in hi]
            guards = [v for v in numeric if v not in bounded]
            size = 1
            for v in bounded:
                size *= hi[v.name] - lo[v.name] + 1
            if self.end_cases is not None and self.cases + size > self.end_cases:
                raise _Exhausted
            if bounded:
                reverts = True      # an argument above its bound reverts (Lemma 1)
            for vals in itertools.product(*(range(lo[v.name], hi[v.name] + 1)
                                            for v in bounded)):
                args = {**base, **{v.name: x for v, x in zip(bounded, vals)},
                        **{v.name: _Guard(v.name) for v in guards}}
                g = _GuardRun(self.system)
                try:
                    nxt = self._run(g, st, Tx(sender, m.contract, method, args, value, blocks))
                    _no_guard(nxt)
                except Revert:
                    reverts = True
                    continue
                except (_Misuse, _Symbolic):
                    raise NotApplicable("a parameter neither bounded nor a guard")
                nxt.revert = False
                feasible = True
                for v in guards:
                    good, bad = _solve(g.bounds, v.name, low0.get(v.name))
                    if bad is not None:
                        reverts = True      # a value violating a conjunct reverts (Lemma 2)
                    feasible &= good is not None
                if not feasible:
                    continue        # every value of the guards reverts
                r = holds(nxt)
                if r is True:
                    return True
                unknown |= r is None
        if reverts:                 # case (b): the flagged state
            key = (id(m), id(st), neg, tuple(env.get(x) for x in self._free(m.body)))
            got = self.at_flagged.get(key)
            if got is None or got[0] is not st:
                got = self.at_flagged[key] = (st, holds(self._flag(st)))
            if got[1] is True:
                return True
            unknown |= got[1] is None
        return None if unknown else False


def evaluate(formula: S.Expr, system: System, st: State, deadline: Optional[float] = None,
             limit: int = MAX_CASES, total: Optional[int] = None
             ) -> Tuple[Optional[bool], int]:
    """The normalized formula (`prepare`) at the state st: (True, False or None, the runs
    of the interpreter); `limit` runs for each outermost call, and `total` in all if given
    (the quick pass of `verify`: 2,000 for each call took 19,993 runs, 6.2 s, at a state of
    lending_int Liquidation_attack_any, 2026-12-15)."""
    en = Enumerator(system, limit, deadline, total)
    try:
        r = en.truth(formula, [st], {})
    except (NotApplicable, _Exhausted):
        r = None
    return r, en.cases
