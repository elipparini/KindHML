"""The check that a formula psi implies a formula phi by the introduction of existentials (rule W
of CERTIFICATES.md, Sect. 4): the instances of `witness.py`, `numwit.py` and `chains.py`, and
the weakened formulas of `fuzz.weakened`. It does not use these modules.

`implies(psi, phi, program)` is None when psi implies phi by the rules below, else the reason.
Both formulas are first normalized: old(t) becomes t for a rigid term t (one that reads no
state: variables, literals, contract addresses and procedures), which has the same value at
every state. A position has a polarity: positive at the root, negative on the left of an
implication and under a negation. At a positive position, a subformula phi' of phi may be
replaced by:
  (1) false;
  (2) g && psi' or psi' && g, where psi' may replace phi' (a conjunct added);
  (3) psi1 || psi2, where psi1 and psi2 may each replace phi';
  (4) exists n . psi', where psi' may replace phi' for a new variable n (the existential
      of psi' is then chosen with the value of n);
  (5) for phi' = exists y1 ... exists yk . theta (a maximal block of existentials), a formula
      that may replace (c_1 && ... && c_k && theta[sigma]), where sigma replaces each y_i
      free in theta by a witness t_i, and c_i is t_i >= 0 for a uint y_i whose witness is not
      a uint variable (true otherwise):
      * a number y: a term of +, -, * over variables, literals, fields, map entries, balances
        and sums (fields and balances read at the state of the existential), of its type (int
        or uint for an int or uint y, real for a real y); under d modalities (minus the
        old(...) around it), y becomes old^d(t), the value of t at the state of the
        existential;
      * a method f followed in the block by its arguments variable x (`exists f : method .
        exists x : calldataargs`): a procedure P that is not a constructor; each modality
        << s : C.f(x) >> becomes << s : C.P(t_1, ..., t_m) >>, where the t_j are terms of the
        types of the parameters of P (as above; also addresses, booleans and null), under the
        same rule old^d; f and x occur nowhere else in theta;
      * a method f without arguments variable: a procedure P, not a constructor, where f
        occurs only in modalities << s : C.f() >>, which become << s : C.P() >>;
      * an address y: a variable introduced by (4) from an address existential whose domain
        is not larger (null in it only if null is in that of y);
      no witness names a variable bound inside theta.
At a negative position, true may replace a subformula. Otherwise the two formulas must have the
same connective, quantifier (up to the name of its variable) or modality, whose parts are
compared in the same way (with the polarity changed under a negation and on the left of an
implication), or be equal up to the names of bound variables.

Each rule replaces a subformula by one that implies it at a positive position (by one that it
implies at a negative position), so psi implies phi. Rules (1)-(4) follow from propositional and
first-order logic. Rule (5) is the introduction of the existentials: at the state of the
existential, theta[sigma] (with old^d(t) under d modalities) is theta at the values of the
witnesses there. Each value is in the domain of its variable: a uint by the conjunct c_i (or as
a uint variable); a method as a procedure that is not a constructor (the domain of method
variables, DESIGN.md Sect. 4); the arguments as the record with the values of the terms for the
parameters of P and the defaults for the others, each in the domain of its parameter by its type
(a uint term denotes a natural at a reachable state); with f(), the parameters of P are
existentially quantified in phi and take their defaults in psi (the encoding of a call with fewer
arguments, `encode_formula.py`). A domain is never empty, so a variable not free in theta needs
no witness (methods: if the program has a procedure besides the constructors).
"""

from __future__ import annotations

import itertools
from typing import Dict, Iterator, Optional

from . import syntax as S

MAX_CANDIDATES = 8      # the candidate witnesses of a variable (the first found)
MAX_CHOICES = 64        # the combinations of candidates tried for a block


class NotInstance(Exception):
    pass


def implies(psi: S.Expr, phi: S.Expr, program: S.Program) -> Optional[str]:
    """None if psi implies phi by the rules of the module docstring, else the reason."""
    try:
        return _Check(program).le(_norm(psi), _norm(phi), True, {})
    except NotInstance as e:
        return str(e)
    except RecursionError:
        return "the formulas are too deep"


# ---------------------------------------------------------------------------- terms

def _children(e):
    for name in getattr(e, "__dataclass_fields__", ()):
        if name == "pos":
            continue
        v = getattr(e, name)
        for x in (v if isinstance(v, tuple) else (v,)):
            if isinstance(x, S.Expr):
                yield name, x


def _pairs(a, b):
    """The children of a and b (of the same class) in the same field, (field, child of a,
    child of b); the elements of a tuple field only if both have as many."""
    for name in getattr(a, "__dataclass_fields__", ()):
        if name == "pos":
            continue
        x, y = getattr(a, name), getattr(b, name)
        if isinstance(x, tuple) and isinstance(y, tuple) and len(x) == len(y):
            for p, q in zip(x, y):
                if isinstance(p, S.Expr) and isinstance(q, S.Expr):
                    yield name, p, q
        elif isinstance(x, S.Expr) and isinstance(y, S.Expr):
            yield name, x, y


def _map(e, f):
    """e with each child x (of field `name`) replaced by f(name, x)."""
    if not hasattr(e, "__dataclass_fields__") or isinstance(e, (S.Type, S.MapType)):
        return e
    changes = {}
    for name in e.__dataclass_fields__:
        if name == "pos":
            continue
        v = getattr(e, name)
        if isinstance(v, tuple):
            new = tuple(f(name, x) if isinstance(x, S.Expr) else x for x in v)
            if any(p is not q for p, q in zip(new, v)):
                changes[name] = new
        elif isinstance(v, S.Expr):
            new = f(name, v)
            if new is not v:
                changes[name] = new
    if not changes:
        return e
    return type(e)(**{**{n: getattr(e, n) for n in e.__dataclass_fields__}, **changes})


def _free_vars(e, bound=frozenset()) -> set:
    if isinstance(e, S.QVar):
        return set() if e.name in bound else {e.name}
    if isinstance(e, S.Quant):
        return _free_vars(e.body, bound | {e.var})
    out: set = set()
    for _, x in _children(e):
        out |= _free_vars(x, bound)
    return out


def _bound(e) -> set:
    out = {e.var} if isinstance(e, S.Quant) else set()
    for _, x in _children(e):
        out |= _bound(x)
    return out


def _rename(e, names: Dict[str, str]):
    """e with each free variable n of `names` named names[n] (simultaneously)."""
    if not names:
        return e
    if isinstance(e, S.QVar):
        return S.QVar(names[e.name], e.type, e.pos) if e.name in names else e
    if isinstance(e, S.Quant) and e.var in names:
        names = {k: v for k, v in names.items() if k != e.var}
    return _map(e, lambda _, x: _rename(x, names))


_STATEFUL = (S.Field, S.Balance, S.SumMap, S.Param, S.Sender, S.Value, S.BlockNum, S.Reverted,
             S.Constructed, S.Modal, S.Old, S.IsEOA, S.FunCall, S.Name, S.Member, S.TxBlocks)


def _rigid(e) -> bool:
    """Whether e reads no state, so that it has the same value at every state."""
    if isinstance(e, _STATEFUL):
        return False
    return all(_rigid(x) for _, x in _children(e))


def _norm(e):
    """e with old(t) replaced by t for each rigid t."""
    if isinstance(e, S.Old):
        arg = _norm(e.arg)
        return arg if _rigid(arg) else (e if arg is e.arg else S.Old(arg, e.pos))
    return _map(e, lambda _, x: _norm(x))


def _old(t, d: int):
    if _rigid(t):
        return t
    for _ in range(d):
        t = S.Old(t)
    return t


_TERMS = (S.QVar, S.IntLit, S.RealLit, S.ToReal, S.BoolLit, S.NullLit, S.ContractAddr, S.Field,
          S.Index, S.Balance, S.SumMap, S.BlockNum, S.Old)


def _term_ok(t) -> bool:
    """Whether t is built by the constructors allowed for witnesses (module docstring)."""
    if isinstance(t, S.BinOp):
        return t.op in ("+", "-", "*") and _term_ok(t.left) and _term_ok(t.right)
    if isinstance(t, S.UnOp):
        return t.op == "-" and _term_ok(t.arg)
    if isinstance(t, _TERMS):
        return all(_term_ok(x) for _, x in _children(t))
    return False


def _bind(ren: Dict[str, str], a: str, b: str) -> Dict[str, str]:
    """`ren` (names of psi -> names of phi) under binders of a in psi and b in phi: the
    variables of psi mapped to b are shadowed in phi."""
    out = {k: v for k, v in ren.items() if v != b}
    out[a] = b
    return out


def _type(e, program: S.Program):
    """The type of a witness term (`_term_ok`), or None if not known."""
    if isinstance(e, S.QVar):
        return e.type
    if isinstance(e, S.IntLit):
        return S.UINT if e.value >= 0 else S.INT
    if isinstance(e, (S.RealLit, S.ToReal)):
        return S.REAL
    if isinstance(e, S.BoolLit):
        return S.BOOL
    if isinstance(e, (S.NullLit, S.ContractAddr)):
        return S.ADDRESS
    if isinstance(e, S.Field):
        c = program.contract(e.contract)
        d = c.field_decl(e.name) if c else None
        return d.type if d and not isinstance(d.type, S.MapType) else None
    if isinstance(e, S.Index):
        if isinstance(e.map, S.Balance):
            return program.balance_type
        if isinstance(e.map, S.Field):
            c = program.contract(e.map.contract)
            d = c.field_decl(e.map.name) if c else None
            return d.type.value if d and isinstance(d.type, S.MapType) else None
        return None
    if isinstance(e, S.SumMap):
        if isinstance(e.map, S.Balance):
            return program.balance_type
        if isinstance(e.map, S.Field):
            c = program.contract(e.map.contract)
            d = c.field_decl(e.map.name) if c else None
            if d and isinstance(d.type, S.MapType):
                return S.REAL if d.type.value == S.REAL else S.INT
        return None
    if isinstance(e, S.BlockNum):
        return S.INT
    if isinstance(e, S.Old):
        return _type(e.arg, program)
    if isinstance(e, S.UnOp) and e.op == "-":
        t = _type(e.arg, program)
        return S.REAL if t == S.REAL else (S.INT if S.is_int(t) else None)
    if isinstance(e, S.BinOp) and e.op in ("+", "-", "*"):
        a, b = _type(e.left, program), _type(e.right, program)
        if a is None or b is None:
            return None
        if a == b == S.REAL:
            return S.REAL
        if S.REAL in (a, b) or not (S.is_int(a) and S.is_int(b)):
            return None
        return S.UINT if a == b == S.UINT and e.op != "-" else S.INT
    return None


def _show(e) -> str:
    from . import pretty
    try:
        return pretty.expr(e)
    except Exception:                   # noqa: BLE001 (a description only)
        return type(e).__name__


# ---------------------------------------------------------------------------- the check

class _Check:
    def __init__(self, program: S.Program):
        self.program = program
        self.memo: Dict[tuple, tuple] = {}
        self.fresh = itertools.count(1)
        self.introduced: Dict[str, S.Quant] = {}    # the variables of rule (4): their binders

    # -------------------------------------------------------------- equality

    def equal(self, a, b, ren: Dict[str, str]) -> bool:
        """Equal up to the names of bound variables (`ren`: names of a -> names of b)."""
        if type(a) is not type(b):
            return False
        if isinstance(a, S.QVar):
            if a.type != b.type:
                return False
            if a.name in ren:
                return ren[a.name] == b.name
            return a.name == b.name and b.name not in ren.values()
        if isinstance(a, S.Quant):
            return (a.kind == b.kind and a.type == b.type and a.nullable == b.nullable
                    and self.equal(a.body, b.body, _bind(ren, a.var, b.var)))
        if not hasattr(a, "__dataclass_fields__") or isinstance(a, (S.Type, S.MapType)):
            return a == b
        for name in a.__dataclass_fields__:
            if name == "pos":
                continue
            x, y = getattr(a, name), getattr(b, name)
            if isinstance(x, tuple):
                if not isinstance(y, tuple) or len(x) != len(y) or not all(
                        self.equal(p, q, ren) if isinstance(p, S.Expr) else p == q
                        for p, q in zip(x, y)):
                    return False
            elif isinstance(x, S.Expr):
                if not self.equal(x, y, ren):
                    return False
            elif x != y:
                return False
        return True

    # -------------------------------------------------------------- the relation

    def le(self, a, b, pos: bool, ren: Dict[str, str]) -> Optional[str]:
        """None if a may replace b at a position of polarity `pos` (module docstring)."""
        key = (id(a), id(b), pos, frozenset(ren.items()))
        if key in self.memo:
            return self.memo[key][0]
        self.memo[key] = ("a cycle", a, b)          # a and b kept: their ids stay theirs
        r = self._le(a, b, pos, ren)
        self.memo[key] = (r, a, b)
        return r

    def _le(self, a, b, pos: bool, ren: Dict[str, str]) -> Optional[str]:
        if self.equal(a, b, ren):
            return None
        if isinstance(a, S.BoolLit) and a.value is (not pos):
            return None                             # (1), or true at a negative position
        first = self.structural(a, b, pos, ren)
        if first is None or not pos:
            return first
        if isinstance(a, S.BinOp) and a.op == "&&":                    # (2)
            if self.le(a.right, b, pos, ren) is None or self.le(a.left, b, pos, ren) is None:
                return None
        if isinstance(a, S.BinOp) and a.op == "||":                    # (3)
            if self.le(a.left, b, pos, ren) is None and self.le(a.right, b, pos, ren) is None:
                return None
        if isinstance(a, S.Quant) and a.kind == "exists":              # (4)
            n = f"{a.var}#{next(self.fresh)}"
            self.introduced[n] = a
            if self.le(_rename(a.body, {a.var: n}), b, pos, ren) is None:
                return None
        if isinstance(b, S.Quant) and b.kind == "exists":              # (5)
            try:
                return self.instantiate(a, b, ren)
            except NotInstance as e:
                return str(e)
        return first

    def structural(self, a, b, pos: bool, ren: Dict[str, str]) -> Optional[str]:
        fail = f"{_show(a)} does not imply {_show(b)}"
        if type(a) is not type(b):
            return fail
        if isinstance(a, S.BinOp) and a.op == b.op and a.op in ("&&", "||"):
            return self.le(a.left, b.left, pos, ren) or self.le(a.right, b.right, pos, ren)
        if isinstance(a, S.BinOp) and a.op == b.op == "->":
            return self.le(a.left, b.left, not pos, ren) or self.le(a.right, b.right, pos, ren)
        if isinstance(a, S.UnOp) and a.op == b.op == "!":
            return self.le(a.arg, b.arg, not pos, ren)
        if isinstance(a, S.Quant) and (a.kind, a.type, a.nullable) == (b.kind, b.type,
                                                                        b.nullable):
            return self.le(a.body, b.body, pos, _bind(ren, a.var, b.var))
        if isinstance(a, S.Modal):
            same = (a.contract == b.contract and len(a.args) == len(b.args)
                    and all(self.equal(x, y, ren) for x, y in
                            [(a.sender, b.sender), (a.proc, b.proc), (a.value, b.value),
                             (a.blocks, b.blocks)] + list(zip(a.args, b.args))))
            if same:
                return self.le(a.body, b.body, pos, ren)
        return fail

    # -------------------------------------------------------------- rule (5)

    def instantiate(self, a, b, ren: Dict[str, str]) -> Optional[str]:
        block = []
        theta = b
        while isinstance(theta, S.Quant) and theta.kind == "exists":
            block.append(theta)
            theta = theta.body
        names = [q.var for q in block]
        if len(set(names)) != len(names):
            raise NotInstance("a block of existentials binds a variable twice")
        quant = {q.var: q for q in block}
        pairs = {q.var: block[i + 1].var for i, q in enumerate(block[:-1])
                 if q.type == S.METHOD and block[i + 1].type == S.ARGS}
        free = _free_vars(theta)
        targets = [y for y in names if y in free and y not in pairs.values()]
        for y in names:
            if y not in free and quant[y].type == S.METHOD and not self._methods():
                raise NotInstance(f"the domain of {y} is empty")
            if quant[y].type == S.ARGS and y in free and y not in pairs.values():
                raise NotInstance(f"{y} is not the arguments of a method variable before it")
        options = []
        for y in targets:
            found: list = []
            for c in self.find(theta, a, y, pairs.get(y), 0, ren, frozenset()):
                if not any(self._same(c, d) for d in found):
                    found.append(c)
                if len(found) >= MAX_CANDIDATES:
                    break
            if not found:
                raise NotInstance(f"no witness of {y} in {_show(a)}")
            options.append(found)
        inner = _bound(theta)
        reason = "no choice of witnesses"
        for choice in itertools.islice(itertools.product(*options), MAX_CHOICES):
            witness: Dict[str, object] = {}
            for y, c in zip(targets, choice):
                if isinstance(c, tuple):
                    witness[y], witness[pairs[y]] = c
                else:
                    witness[y] = c
            try:
                for y in targets:
                    self.typed(y, quant[y], witness, pairs, inner)
                body = self.subst(theta, witness, quant, pairs, 0)
            except NotInstance as e:
                reason = str(e)
                continue
            for q in reversed(block):
                t = witness.get(q.var)
                if q.type == S.UINT and t is not None and not (
                        isinstance(t, S.QVar) and t.type == S.UINT):
                    body = S.BinOp("&&", S.BinOp(">=", t, S.IntLit(0)), body)
            r = self.le(a, body, True, ren)
            if r is None:
                return None
            reason = r
        return reason

    def _same(self, c, d) -> bool:
        if isinstance(c, tuple) != isinstance(d, tuple):
            return False
        if isinstance(c, tuple):
            return (self.equal(c[0], d[0], {}) and len(c[1]) == len(d[1])
                    and all(self.equal(p, q, {}) for p, q in zip(c[1], d[1])))
        return self.equal(c, d, {})

    def _methods(self) -> bool:
        return any(p.name != S.CONSTRUCTOR for c in self.program.contracts for p in c.procs)

    def find(self, theta, a, y: str, x: Optional[str], depth: int, ren: Dict[str, str],
             local: frozenset) -> Iterator[object]:
        """Candidate witnesses of y in a: walking theta and a together, from each occurrence of
        y in theta (with its arguments variable x, for a method), skipping the conjuncts and
        the quantifiers that a adds. A candidate is a term in the names of phi (for a method
        with x: the procedure and the terms of its arguments)."""
        if isinstance(theta, S.Modal) and isinstance(theta.proc, S.QVar) \
                and theta.proc.name == y:
            if isinstance(a, S.Modal) and isinstance(a.proc, S.ProcConst):
                if x is None:
                    yield a.proc
                else:
                    terms = tuple(self.unold(t, depth, ren, local) for t in a.args)
                    if None not in terms:
                        yield a.proc, terms
        elif isinstance(theta, S.QVar) and theta.name == y:
            t = self.unold(a, depth, ren, local)
            if t is not None:
                yield t
            return
        elif isinstance(theta, S.Quant) and theta.var == y:
            return                                  # shadowed
        elif type(theta) is type(a) and getattr(theta, "op", None) == getattr(a, "op", None) \
                and getattr(theta, "kind", None) == getattr(a, "kind", None):
            loc = local | {a.var} if isinstance(a, S.Quant) else local
            for name, tx, ax in _pairs(theta, a):
                d = depth + (1 if isinstance(theta, S.Modal) and name == "body" else 0) \
                    - (1 if isinstance(theta, S.Old) else 0)
                yield from self.find(tx, ax, y, x, d, ren, loc)
        if isinstance(a, S.BinOp) and a.op == "&&":
            yield from self.find(theta, a.right, y, x, depth, ren, local)
            yield from self.find(theta, a.left, y, x, depth, ren, local)
        if isinstance(a, S.Quant):
            yield from self.find(theta, a.body, y, x, depth, ren, local | {a.var})
        if isinstance(theta, S.Quant):
            yield from self.find(theta.body, a, y, x, depth, ren, local)

    def unold(self, t, depth: int, ren: Dict[str, str], local: frozenset):
        """The term at the state of the existential whose value t, found under `depth`
        modalities, has (t itself if rigid, else t = old^depth(t')), in the names of phi;
        None if there is none or it names a variable bound below the existential."""
        if depth < 0:
            return None
        if not _rigid(t):
            for _ in range(depth):
                if not isinstance(t, S.Old):
                    return None
                t = t.arg
        if _free_vars(t) & local:
            return None
        return _rename(t, ren)

    def typed(self, y: str, q: S.Quant, witness: dict, pairs: dict, inner: set) -> None:
        t = witness[y]
        if q.type == S.METHOD:
            if not isinstance(t, S.ProcConst) or t.proc == S.CONSTRUCTOR:
                raise NotInstance(f"the witness of {y} is not a procedure other than a"
                                  " constructor")
            c = self.program.contract(t.contract)
            p = c.proc(t.proc) if c else None
            if p is None:
                raise NotInstance(f"no procedure {t.contract}.{t.proc}")
            x = pairs.get(y)
            if x is not None:
                terms = witness[x]
                if len(terms) != len(p.params):
                    raise NotInstance(f"{t.proc} has {len(p.params)} parameters")
                for v, term in zip(p.params, terms):
                    self.term(f"argument {v.name} of {t.proc}", v.type, term, inner)
            return
        if q.type == S.ADDRESS:
            binder = self.introduced.get(t.name) if isinstance(t, S.QVar) else None
            if binder is None or binder.type != S.ADDRESS or (binder.nullable
                                                             and not q.nullable):
                raise NotInstance(f"the witness of the address {y} is not an existential"
                                  " variable over the same addresses")
            return
        if q.type not in (S.INT, S.UINT, S.REAL):
            raise NotInstance(f"no witness for the type {q.type} of {y}")
        self.term(y, S.INT if q.type == S.UINT else q.type, t, inner)

    def term(self, what: str, ty, t, inner: set) -> None:
        if not _term_ok(t):
            raise NotInstance(f"the witness {_show(t)} of {what} is not a term of the"
                              " allowed form")
        clash = _free_vars(t) & inner
        if clash:
            raise NotInstance(f"the witness of {what} names {sorted(clash)}, bound inside"
                              " the existential")
        tt = _type(t, self.program)
        ok = (tt in (S.INT, S.UINT) if ty == S.INT else tt == ty)
        if not ok:
            raise NotInstance(f"the witness {_show(t)} of {what} has type {tt}, not {ty}")

    def subst(self, e, witness: dict, quant: dict, pairs: dict, depth: int):
        if isinstance(e, S.Modal) and isinstance(e.proc, S.QVar) and e.proc.name in witness:
            f = e.proc.name
            x = pairs.get(f)
            if x is None:
                if e.args:
                    raise NotInstance(f"{f} is called with arguments but has no arguments"
                                      " variable")
                terms: tuple = ()
            else:
                if not (len(e.args) == 1 and isinstance(e.args[0], S.QVar)
                        and e.args[0].name == x):
                    raise NotInstance(f"{f} is called without its arguments {x}")
                terms = tuple(_old(t, depth) for t in witness[x])
            rec = lambda v: self.subst(v, witness, quant, pairs, depth)
            return S.Modal(rec(e.sender), e.contract, witness[f], terms, rec(e.value),
                           rec(e.blocks), self.subst(e.body, witness, quant, pairs, depth + 1),
                           e.pos)
        if isinstance(e, S.QVar) and e.name in witness:
            if quant[e.name].type in (S.METHOD, S.ARGS):
                raise NotInstance(f"{e.name} occurs outside the modalities that call it")
            if depth < 0:
                raise NotInstance(f"{e.name} occurs before the state of its existential")
            return _old(witness[e.name], depth)
        if isinstance(e, S.Quant) and e.var in witness:
            return e
        return _map(e, lambda name, v: self.subst(
            v, witness, quant, pairs,
            depth + (1 if isinstance(e, S.Modal) and name == "body" else 0)
            - (1 if isinstance(e, S.Old) else 0)))
