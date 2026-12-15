"""Reference interpreter of the operational semantics (for testing only).

This module implements the semantics of Sect. `sec:contracts` (Figs. `fig:semanticsExpr`,
`fig:semanticsSt`, and the transaction rule) directly on the resolved AST, independently of
`desugar.py` and of the encoding. The premises of the transaction rule are those of the paper
plus assumption A5 and the extensions of DESIGN.md, Sect. 4:

* the sender of a transaction is a user (neither `null` nor a contract); in a contract call,
  the sender is the calling contract;
* the constructor is called exactly once, before any other procedure;
* a non-payable procedure requires value 0; a payable one transfers the value, which must
  be nonnegative and covered by the sender's balance;
* `uint` parameters must be nonnegative, and so must values assigned to `uint` fields;
* a transfer requires 0 <= amount <= balance of the contract and a recipient different
  from the contract;
* division by zero reverts; division is Euclidean, as in SMT-LIB (`div`, `mod`), or of
  reals (Fractions) if an operand is real;
* the transaction increases `block_num` by its `blocks` (>= 0, else it reverts), before
  `initPay`; a reverted transaction leaves the state, hence the block number, unchanged.

A flagged state is represented by a `State` (with `revert` as the flag b).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, Tuple

from . import syntax as S
from .model import NULL, System


class Revert(Exception):
    pass


def smt_div(a: int, b: int) -> int:
    """SMT-LIB integer division: a = b*q + r with 0 <= r < |b|."""
    q = a // b if b > 0 else -((-a) // b)
    if a - b * q < 0:
        q += 1 if b < 0 else -1
    return q


def smt_mod(a: int, b: int) -> int:
    return a - b * smt_div(a, b)


def sum_map(e: S.SumMap, st: "State"):
    key = None if isinstance(e.map, S.Balance) else (e.map.contract, e.map.name)
    m = st.balance if key is None else st.fields[key]
    return sum(m.values()) + st.sum_offsets.get(key, 0)


def divide(e: S.BinOp, a, b):
    """a / b or a % b (b nonzero): of reals if e is real, else Euclidean."""
    if e.real:
        return Fraction(a) / b
    return smt_div(a, b) if e.op == "/" else smt_mod(a, b)


@dataclass
class State:
    balance: Dict[str, int]
    constructed: Dict[str, bool]
    fields: Dict[Tuple[str, str], object]        # map fields are dicts address -> value
    block_num: int = 0
    revert: bool = False
    # parameterized mode: sum(m) minus the sum of the entries of m (None: the balances), for
    # a free state whose sums count users outside the system; the transactions keep it
    sum_offsets: Dict[object, object] = field(default_factory=dict)

    def copy(self) -> "State":
        return State(dict(self.balance), dict(self.constructed),
                     {k: (dict(v) if isinstance(v, dict) else v) for k, v in self.fields.items()},
                     self.block_num, self.revert, dict(self.sum_offsets))


@dataclass(frozen=True)
class Tx:
    sender: str
    contract: str                                # the called address (cx)
    method: Tuple[str, str]                      # (contract, procedure) (fx)
    args: Dict[str, object] = field(default_factory=dict)   # parameter name -> value
    value: int = 0
    blocks: int = 0                              # increase of the block number


def default(t: S.AnyType, system: System):
    if isinstance(t, S.MapType):
        return {a: default(t.value, system) for a in system.addresses}
    return {S.INT: 0, S.UINT: 0, S.REAL: Fraction(0), S.BOOL: False, S.ADDRESS: NULL}[t]


def initial_state(system: System, balances: Dict[str, int], block_num: int = 0) -> State:
    """An initial state: the given (nonnegative) balances, 0 for the other addresses, and the
    given (nonnegative) block number."""
    return State(
        balance={a: balances.get(a, 0) for a in system.addresses},
        constructed={c.name: False for c in system.contracts},
        fields={(c.name, f.name): default(f.type, system)
                for c in system.contracts for f in c.fields},
        block_num=block_num)


class Interpreter:
    def __init__(self, system: System):
        self.system = system

    # ------------------------------------------------------------ transactions

    def step(self, state: State, tx: Tx) -> State:
        """The flagged transition (σ, b) ↦_T (σ', 0), or (σ, 1) if T is not valid in σ."""
        try:
            out = self.transaction(state.copy(), tx)
            out.revert = False
            return out
        except Revert:
            out = state.copy()
            out.revert = True
            return out

    def transaction(self, st: State, tx: Tx) -> State:
        c = self.system.program.contract(tx.contract)
        if c is None or tx.method[0] != c.name:
            raise Revert
        p = c.proc(tx.method[1])
        if tx.sender not in self.system.users:
            raise Revert
        if self.system.uses_block_num:
            if tx.blocks < 0:
                raise Revert
            st.block_num += tx.blocks
        if p.payable:
            self.send(st, tx.sender, c.name, tx.value)
        elif tx.value != 0:
            raise Revert
        if p.name == S.CONSTRUCTOR:
            if st.constructed[c.name]:
                raise Revert
            st.constructed[c.name] = True
        elif not st.constructed[c.name]:
            raise Revert
        env = {"sender": tx.sender, "value": tx.value, "this": c.name, "args": dict(tx.args)}
        for x in p.params:
            if x.type == S.UINT and self.negative(tx.args[x.name]):
                raise Revert
        self.exec(p.body, st, env)
        return st

    def negative(self, v) -> bool:
        """v < 0, for a value of a uint parameter or field (a hook: the runs of
        `enumeration.py` with symbolic arguments record it as a constraint)."""
        return v < 0

    @staticmethod
    def send(st: State, src: str, dst: str, amount: int):
        if not (st.balance[src] >= amount >= 0 and src != dst):
            raise Revert
        st.balance[src] -= amount
        st.balance[dst] += amount

    # ------------------------------------------------------------ statements

    def exec(self, s: S.Stmt, st: State, env) -> None:
        if isinstance(s, S.Skip):
            return
        if isinstance(s, S.Require):
            if not self.eval(s.cond, st, env):
                raise Revert
            return
        if isinstance(s, S.Seq):
            for x in s.stmts:
                self.exec(x, st, env)
            return
        if isinstance(s, S.If):
            self.exec(s.then if self.eval(s.cond, st, env) else s.orelse, st, env)
            return
        if isinstance(s, S.Assign):
            c = env["this"]
            t = self.system.field_type(c, s.target)
            vt = t.value if isinstance(t, S.MapType) else t
            key = self.eval(s.key, st, env) if s.key is not None else None
            v = self.eval(s.value, st, env)
            if vt == S.UINT and self.negative(v):
                raise Revert
            if key is None:
                st.fields[(c, s.target)] = v
            else:
                st.fields[(c, s.target)][key] = v
            return
        if isinstance(s, S.Transfer):
            to = self.eval(s.to, st, env)
            amount = self.eval(s.amount, st, env)
            self.send(st, env["this"], to, amount)
            return
        if isinstance(s, S.Call):
            # Contract call: the actual parameters and the value are evaluated first; the
            # call is valid under the premises of a transaction except those on the sender.
            c = self.system.program.contract(s.callee.contract)
            p = c.proc(s.proc)
            args = {x.name: self.eval(a, st, env) for x, a in zip(p.params, s.args)}
            value = self.eval(s.value, st, env)
            caller = env["this"]
            if p.payable:
                self.send(st, caller, c.name, value)
            elif value != 0:
                raise Revert
            if not st.constructed[c.name]:
                raise Revert
            if any(x.type == S.UINT and self.negative(args[x.name]) for x in p.params):
                raise Revert
            self.exec(p.body, st, {"sender": caller, "value": value, "this": c.name,
                                   "args": args})
            return
        raise NotImplementedError(f"statement {s!r}")

    # ------------------------------------------------------------ expressions

    def eval(self, e: S.Expr, st: State, env):
        if isinstance(e, (S.IntLit, S.RealLit, S.BoolLit)):
            return e.value
        if isinstance(e, S.ToReal):
            return Fraction(self.eval(e.arg, st, env))
        if isinstance(e, S.NullLit):
            return NULL
        if isinstance(e, S.ContractAddr):
            return e.contract
        if isinstance(e, S.Field):
            return st.fields[(e.contract, e.name)]
        if isinstance(e, S.Param):
            return env["args"][e.name]
        if isinstance(e, S.Index):
            key = self.eval(e.key, st, env)
            if isinstance(e.map, S.Balance):
                return st.balance[key]
            return st.fields[(e.map.contract, e.map.name)][key]
        if isinstance(e, S.Sender):
            return env["sender"]
        if isinstance(e, S.Value):
            return env["value"]
        if isinstance(e, S.BlockNum):
            return st.block_num
        if isinstance(e, S.IsEOA):
            return self.eval(e.arg, st, env) in self.system.users
        if isinstance(e, S.SumMap):
            return sum_map(e, st)
        if isinstance(e, S.UnOp):
            v = self.eval(e.arg, st, env)
            return (not v) if e.op == "!" else -v
        if isinstance(e, S.BinOp):
            # Strict evaluation: a division by zero anywhere in e makes e undefined
            # (def(e) of Appendix `app:correctness:transition`).
            op = e.op
            a, b = self.eval(e.left, st, env), self.eval(e.right, st, env)
            if op == "&&":
                return a and b
            if op == "||":
                return a or b
            if op == "->":
                return (not a) or b
            if op in ("/", "%"):
                if b == 0:
                    raise Revert
                return divide(e, a, b)
            return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b,
                    "<": lambda: a < b, "<=": lambda: a <= b, ">": lambda: a > b,
                    ">=": lambda: a >= b, "==": lambda: a == b, "!=": lambda: a != b}[op]()
        raise NotImplementedError(f"expression {e!r}")


# ---------------------------------------------------------------- formulae

def real_domain(int_domain) -> list:
    """The integers of `int_domain` and the midpoints of consecutive ones (bounded
    evaluation of real quantifiers, for tests)."""
    ints = sorted(set(int_domain))
    return sorted({Fraction(v) for v in ints}
                  | {Fraction(a + b, 2) for a, b in zip(ints, ints[1:])})


def _of_type(v, t):
    """The number v (from a solver's model) as a value of the number type t, or None."""
    if isinstance(v, bool) or not isinstance(v, (int, Fraction)):
        return None
    if t == S.REAL:
        return Fraction(v)
    if t in (S.INT, S.UINT) and Fraction(v).denominator == 1 and (t == S.INT or v >= 0):
        return int(v)
    return None


class FormulaEvaluator:
    """Bounded evaluation of formulae (Fig. `fig:logSem`) over a sequence of flagged states,
    head first. Quantified integers range over `int_domain`, reals over `int_domain` and the
    midpoints of its consecutive elements; the other domains are those of DESIGN.md:
    addresses but null, methods but constructors, args as records over ParamVars.
    For tests only: with an unbounded domain the result may differ."""

    def __init__(self, system: System, int_domain, max_records=None, rnd=None):
        self.system = system
        self.interp = Interpreter(system)
        self.ints = list(int_domain)
        self.reals = real_domain(self.ints)
        self.max_records, self.rnd = max_records, rnd
        # values tried first for the quantified variables of these names (the fuzzer guided by
        # a counterexample to induction gives its values of the universal variables)
        self.extra: Dict[str, list] = {}

    def values(self, t: S.Type, quantifier: bool = True):
        if t == S.INT:
            return self.ints
        if t == S.REAL:
            return self.reals
        if t == S.UINT:
            return [v for v in self.ints if v >= 0]
        if t == S.BOOL:
            return [False, True]
        if t == S.ADDRESS:
            return [a for a in self.system.addresses if a != NULL or not quantifier]
        if t == S.METHOD:
            return [(c.name, p.name) for c, p in self.system.methods if p.name != S.CONSTRUCTOR]
        raise ValueError(t)

    def records(self, params):
        """All assignments of the given parameters (ParamVar list), or, if there are more
        than `max_records`, a random sample of them (bounded evaluation, for the search of
        candidate counterexamples, `fuzz.py`)."""
        domains = [(v, self.values(v.type, quantifier=False)) for v in params]
        size = 1
        for _, d in domains:
            size *= len(d)
        if self.max_records is not None and size > self.max_records:
            return [{(v.contract, v.proc, v.name): self.rnd.choice(d) for v, d in domains}
                    for _ in range(self.max_records)]
        out = [{}]
        for v, d in domains:
            out = [{**r, (v.contract, v.proc, v.name): x} for r in out for x in d]
        return out

    def holds(self, e: S.Expr, seq, env=None) -> bool:
        return bool(self.eval(e, seq, env or {}))

    def eval(self, e: S.Expr, seq, env):
        st = seq[0]
        ev = lambda x: self.eval(x, seq, env)
        if isinstance(e, (S.IntLit, S.RealLit, S.BoolLit)):
            return e.value
        if isinstance(e, S.ToReal):
            return Fraction(ev(e.arg))
        if isinstance(e, S.NullLit):
            return NULL
        if isinstance(e, S.ContractAddr):
            return e.contract
        if isinstance(e, S.ProcConst):
            return (e.contract, e.proc)
        if isinstance(e, S.QVar):
            return env[e.name]
        if isinstance(e, S.Field):
            return st.fields[(e.contract, e.name)]
        if isinstance(e, S.Index):
            key = ev(e.key)
            if isinstance(e.map, S.Balance):
                return st.balance[key]
            return st.fields[(e.map.contract, e.map.name)][key]
        if isinstance(e, S.BlockNum):
            return st.block_num
        if isinstance(e, S.Reverted):
            return st.revert
        if isinstance(e, S.Old):
            return self.eval(e.arg, seq[1:], env)
        if isinstance(e, S.IsEOA):
            return ev(e.arg) in self.system.users
        if isinstance(e, S.SumMap):
            return sum_map(e, st)
        if isinstance(e, S.UnOp):
            v = ev(e.arg)
            return (not v) if e.op == "!" else -v
        if isinstance(e, S.BinOp) and e.op in ("&&", "||", "->"):
            # short-circuit: the right operand only when it decides. The operands have no
            # effects, so the value is the same whenever both evaluate; the bounded evaluation
            # of the fuzzer no longer runs the calls of a modality whose premise is false
            # (lending_int_v2 Health_non_interference: 3 times faster, 2026-11-05). It draws
            # fewer random samples, so its later samples differ from those of earlier runs.
            a = ev(e.left)
            if e.op == "&&":
                return a and ev(e.right)
            if e.op == "||":
                return a or ev(e.right)
            return (not a) or ev(e.right)
        if isinstance(e, S.BinOp):
            a, b = ev(e.left), ev(e.right)
            op = e.op
            if op in ("/", "%"):
                if b == 0:
                    return 0                   # unspecified, as in lustre_eval
                return divide(e, a, b)
            return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b,
                    "<": lambda: a < b, "<=": lambda: a <= b, ">": lambda: a > b,
                    ">=": lambda: a >= b, "==": lambda: a == b, "!=": lambda: a != b}[op]()
        if isinstance(e, S.Quant):
            if e.type == S.ARGS:
                domain = self.records(self.system.param_vars)
            else:
                domain = self.values(e.type)
                extra = [x for x in (_of_type(v, e.type) for v in self.extra.get(e.var, ()))
                         if x is not None and x not in domain]
                if extra:
                    domain = extra + list(domain)
            results = (self.eval(e.body, seq, {**env, e.var: v}) for v in domain)
            return all(results) if e.kind == "forall" else any(results)
        if isinstance(e, S.Modal):
            return self.modal(e, seq, env)
        raise NotImplementedError(f"formula {e!r}")

    def modal(self, e: S.Modal, seq, env) -> bool:
        st = seq[0]
        ev = lambda x: self.eval(x, seq, env)
        sender, value = ev(e.sender), ev(e.value)
        method = ev(e.proc)
        params = self.system.params_of(*method)
        if isinstance(e.proc, S.ProcConst):
            arg_choices = [{v.name: ev(a) for v, a in zip(params, e.args)}]
        elif e.args:
            record = env[e.args[0].name]
            arg_choices = [{v.name: record[(v.contract, v.proc, v.name)] for v in params}]
        else:                                    # h(): parameters existentially quantified
            arg_choices = [{k[2]: x for k, x in r.items()} for r in self.records(params)]
        blocks = ev(e.blocks)
        for args in arg_choices:
            nxt = self.interp.step(st, Tx(sender, e.contract, method, args, value, blocks))
            if self.eval(e.body, [nxt] + list(seq), env):
                return True
        return False
