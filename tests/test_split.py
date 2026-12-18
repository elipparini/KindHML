"""Exact checks at a concrete state by splitting the finite quantifiers (`split.py`, DESIGN.md
Sect. 7.14, 2026-12-18), and the lifting of if-then-else terms of integer sort in the checks
of z3 directly (`direct.lift_int_ites`)."""
from fractions import Fraction

import z3

from kindhml import direct
from kindhml import split
from kindhml import syntax as S
from kindhml import verify as V
from kindhml.builder import parse
from kindhml.invariants import Checks
from kindhml.reference import Interpreter, Tx, initial_state
from kindhml.typecheck import check

SOURCE = """
pragma balance real;

contract C {
    real x;
    mapping (address => real) d;
    int last;

    constructor() { }

    function put(real v) public { require(v > 0); d[msg.sender] += v; x = x + v; }
    function take(real v) public {
        require(v > 0 && d[msg.sender] >= v);
        if (block.number > last) { last = block.number; }
        d[msg.sender] -= v; x = x - v;
    }
    function give(address to, real v) public {
        require(v > 0 && d[msg.sender] >= v); d[msg.sender] -= v; d[to] += v;
    }
}
contract D {
    real y;
    constructor() { }
    function poke(real v) public { y = v; }
}
property Can_take {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists f : method . exists args : calldataargs .
    << a : C.f(args) >> C.d[a] < old(C.d[a])
}
property Can_take_five {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists f : method . exists args : calldataargs .
    << a : C.f(args) >> C.d[a] < old(C.d[a]) - 5
}
property Two_takes {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists f : method . exists args : calldataargs . exists g : method .
    exists args2 : calldataargs .
    << a : C.f(args) >> << a : C.g(args2) >> C.d[a] < old(old(C.d[a])) - 5
}
property No_loss_of_others {
    forall a : address . forall b : address . forall f : method .
    forall args : calldataargs .
    (is_EOA(a) && a != b) -> << a : C.f(args) >> C.d[b] >= old(C.d[b])
}
property Moves_keep_others {
    forall a : address . forall b : address . forall f : method .
    forall args : calldataargs .
    ((f == C.put || f == C.give) && is_EOA(a) && a != b) ->
    << a : C.f(args) >> C.d[b] >= old(C.d[b])
}
property Shared_record_holds {
    forall a : address . forall f : method . forall g : method .
    forall args : calldataargs .
    is_EOA(a) -> ((<< a : C.f(args) >> C.d[a] >= 0) && (<< a : D.g(args) >> C.x >= 0))
}
property Shared_record_fails {
    forall a : address . forall f : method . forall g : method .
    forall args : calldataargs .
    is_EOA(a) -> ((<< a : C.f(args) >> C.d[a] >= 0) && (<< a : D.g(args) >> D.y <= 5))
}
property No_gain_of_others {
    forall a : address . forall b : address . forall f : method .
    forall args : calldataargs .
    (is_EOA(a) && a != b) -> << a : C.f(args) >> C.d[b] <= old(C.d[b])
}
"""


def setup(users=2):
    prog = check(parse(SOURCE))[0]
    checks = Checks(prog, users, V.DEFAULT_MODE, V.DEFAULT_EXPAND)
    return prog, checks


def state(checks, deposit):
    """u1 deposits `deposit` into C, after the constructors (block 3)."""
    system = checks.enc.system
    interp = Interpreter(system)
    st = initial_state(system, {a: 0 for a in system.addresses if a != "null"}, 0)
    for tx in (Tx("u1", "C", ("C", "constructor"), {}, 0, 1),
               Tx("u1", "D", ("D", "constructor"), {}, 0, 1),
               Tx("u1", "C", ("C", "put"), {"v": Fraction(deposit)}, 0, 1)):
        st = interp.step(st, tx)
        assert not st.revert
    return st


def test_the_split_decides_both_ways():
    prog, checks = setup()
    sp = split.Splitter(checks)
    st = state(checks, 2)
    # take(v) lowers d[u1]; by more than 5 only with more than 5 deposited
    assert sp.check(prog.prop("Can_take"), st, 120) is True
    assert sp.check(prog.prop("Can_take_five"), st, 120) is False
    assert sp.check(prog.prop("Can_take_five"), state(checks, 7), 120) is True
    # two calls: at most the deposit can leave
    assert sp.check(prog.prop("Two_takes"), st, 240) is False
    assert sp.check(prog.prop("Two_takes"), state(checks, 7), 240) is True


def test_the_methods_of_other_contracts_have_one_representative():
    prog, checks = setup()
    sp = split.Splitter(checks)
    q = prog.prop("Can_take").formula.body.right
    assert isinstance(q, S.Quant) and q.type == S.METHOD
    values = sp._values(q, q.body)
    assert [v for v in values if v[0] == "C"] == [("C", "put"), ("C", "take"), ("C", "give")]
    assert [v for v in values if v[0] != "C"] == [("D", "poke")]


def test_an_argument_record_becomes_the_parameters_of_the_procedure():
    prog, checks = setup()
    q = prog.prop("Can_take").formula.body.right        # exists f . exists args . ...
    body = split.substitute(q.body, "f", S.ProcConst("C", "give"))
    out = split.expand_records(body, checks.enc.system)
    names = []
    while isinstance(out, S.Quant):
        names.append((out.var, out.type))
        out = out.body
    assert names == [("args__to", S.ADDRESS), ("args__v", S.REAL)]
    assert isinstance(out, S.Modal) and [a.name for a in out.args] == ["args__to", "args__v"]


def test_a_universal_record_becomes_universal_parameters():
    prog, checks = setup()
    q = prog.prop("No_loss_of_others").formula.body.body     # forall f . forall args . ...
    body = split.substitute(q.body, "f", S.ProcConst("C", "give"))
    out = split.expand_records(body, checks.enc.system)
    names = []
    while isinstance(out, S.Quant):
        names.append((out.kind, out.var, out.type))
        out = out.body
    assert names == [("forall", "args__to", S.ADDRESS), ("forall", "args__v", S.REAL)]


def test_universal_quantifiers_over_parameters_are_split():
    # forall f . forall args: give(to, v) has a parameter of type address, which the encoding
    # does not take; the split enumerates it (one case per receiver)
    prog, checks = setup()
    sp = split.Splitter(checks)
    st = state(checks, 2)
    assert sp.check(prog.prop("No_loss_of_others"), st, 240) is True
    assert sp.check(prog.prop("No_gain_of_others"), st, 240) is False     # u1 gives to b
    assert sp.stats["undecided"] == 0, sp.reasons


def test_a_method_variable_also_compared_is_a_constant_in_its_calls():
    # f is compared, so it stays a variable in the comparison, but its calls take one
    # procedure each, and the record of give(to, v) becomes its parameters
    prog, checks = setup()
    sp = split.Splitter(checks)
    assert sp.check(prog.prop("Moves_keep_others"), state(checks, 2), 240) is True
    assert sp.stats["undecided"] == 0, sp.reasons


def test_a_record_shared_by_procedures_becomes_their_parameters():
    # one record for C.put and D.poke: each call takes the parameters of its procedure
    prog, checks = setup()
    q = prog.prop("Shared_record_holds").formula.body.body   # forall g . forall args . ...
    body = split.substitute(q.body, "g", S.ProcConst("D", "poke"))
    body = split.substitute(body, "f", S.ProcConst("C", "put"))
    out = split.expand_records(body, checks.enc.system)
    names = []
    while isinstance(out, S.Quant):
        names.append((out.var, out.type))
        out = out.body
    assert names == [("args__C_put__v", S.REAL), ("args__D_poke__v", S.REAL)]
    sp = split.Splitter(checks)
    st = state(checks, 2)
    assert sp.check(prog.prop("Shared_record_holds"), st, 240) is True
    assert sp.check(prog.prop("Shared_record_fails"), st, 240) is False    # poke(6)
    assert sp.stats["undecided"] == 0, sp.reasons


def test_a_record_used_with_a_method_variable_is_kept():
    prog, checks = setup()
    q = prog.prop("Can_take").formula.body.right
    assert split.expand_records(q.body, checks.enc.system) is q.body


def test_integer_if_then_else_terms_are_lifted_out_of_atoms():
    x = z3.Real("x")
    f = z3.Exists([x], z3.And(x > 0, 64 > z3.If(x > 1, z3.IntVal(30), z3.IntVal(64))))
    g = direct.lift_int_ites(f)
    s = z3.Solver()
    s.add(f != g)
    assert s.check() == z3.unsat                              # equivalent
    direct.check_fragment(z3.simplify(g))                     # no integer term left
    assert direct._find_int_ite(z3.simplify(g)) is None


def test_the_tool_refutes_a_property_with_method_variables_on_a_real_program():
    # the exact checks of such properties go to the split and to Kind 2
    # (`verify.split_or_kind2`); any of them may give the verdict
    prog, _ = setup()
    o = V.verify(prog, prog.prop("Can_take_five"), 2, 300)
    assert o.status == "invalid"


def test_a_check_goes_on_where_the_last_one_stopped():
    prog, checks = setup()
    sp = split.Splitter(checks)
    st = state(checks, 2)
    prop = prog.prop("Two_takes")
    sp.check(prop, st, 2)                     # possibly stopped early
    assert sp.check(prop, st, 240) is False
    calls = sp.stats["solver"]
    assert sp.check(prop, st, 240) is False   # every leaf known: no more solver calls
    assert sp.stats["solver"] == calls
