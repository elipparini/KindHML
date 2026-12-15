"""Completion towards the premise of a property (`extend.premise`, `Completion` with a goal,
2026-12-15): the solver proposes a transaction after which the premise holds, which random
transactions almost never reach, and random walks from such states give more of them."""

import time

import pytest

from kindhml import extend
from kindhml import syntax as S
from kindhml import verify as V
from kindhml.builder import parse
from kindhml.fuzz import Fuzzer
from kindhml.invariants import Checks
from kindhml.reference import FormulaEvaluator, Tx
from kindhml.typecheck import check

SOURCE = """
contract C {
    int n;
    int m;
    mapping (address => int) t;

    constructor() { }

    function set(int v) public { require(v > 0); n = v; }
    function give(address to, int v) public { require(v > 0 && v <= 3); t[to] += v; }
    function bump() public { m = m + 1; }
    function add(int v) public { require(v > 0 && v <= t[msg.sender]); m = m + v; }
}
property Bump_at_777 {
    forall a : address . (is_EOA(a) && C.n == 777 && C.t[a] > 0) ->
    << a : C.bump() >> C.m > old(C.m)
}
property Add_six_at_777 {
    forall a : address . (is_EOA(a) && C.n == 777 && C.t[a] > 0) ->
    exists v : int . << a : C.add(v) >> C.m > old(C.m) + 5
}
property Unused_variable {
    forall a : address . forall b : address . (C.t[a] > 0) ->
    << b : C.bump() >> C.m > old(C.m)
}
property No_premise {
    C.n >= 0
}
"""


def program():
    return check(parse(SOURCE))[0]


def test_the_premise_is_the_closure_of_the_antecedents():
    prog = program()
    goal = extend.premise(prog.prop("Bump_at_777"))
    assert isinstance(goal, S.Quant) and goal.kind == "exists" and goal.var == "a"
    assert extend.premise(prog.prop("No_premise")) is None
    # b occurs only in the conclusion: no quantifier for it
    goal = extend.premise(prog.prop("Unused_variable"))
    assert isinstance(goal, S.Quant) and goal.var == "a" and not isinstance(goal.body, S.Quant)


def test_the_solver_reaches_the_premise_and_the_walks_vary_it():
    prog = program()
    prop = prog.prop("Bump_at_777")
    checks = Checks(prog, 2, V.DEFAULT_MODE, V.DEFAULT_EXPAND)
    goal = extend.premise(prop)
    comp = extend.Completion.make(checks, prop, goal)
    assert comp is not None
    fuzzer = Fuzzer(checks.enc.system, "premise")
    ev = FormulaEvaluator(checks.enc.system, [0])
    reached = 0
    for _, st, tx in comp.candidates(fuzzer, time.time() + 20):
        nxt = fuzzer.interp.step(st, tx)
        assert not nxt.revert
        assert ev.holds(goal, [nxt])
        reached += 1
        if comp.region_found >= 3:
            break
    assert reached >= 3 and comp.region_found >= 1


def test_the_tool_refutes_a_property_false_at_its_premise():
    # false where t[a] <= 5: reached by set(777) and give(a, v); the enumeration bounds v by
    # the requires of add (any method of the tool may give the verdict)
    prog = program()
    o = V.verify(prog, prog.prop("Add_six_at_777"), 2, 120)
    assert o.status == "invalid"



def test_the_distance_to_the_premise():
    # 0 exactly in the premise; closer as the conjuncts get closer to holding
    prog = program()
    prop = prog.prop("Bump_at_777")
    checks = Checks(prog, 2, V.DEFAULT_MODE, V.DEFAULT_EXPAND)
    comp = extend.Completion.make(checks, prop, extend.premise(prop))
    if comp.toward is None:
        pytest.skip("KINDHML_PREMISE_DISTANCE=0")
    fuzzer = Fuzzer(checks.enc.system, "distance")
    _, st = fuzzer.constructed("distance")
    u = checks.enc.system.users[0]

    def call(s, proc, **args):
        nxt = fuzzer.interp.step(s, Tx(u, "C", ("C", proc), args))
        assert not nxt.revert
        return nxt
    s700, s777 = call(st, "set", v=700), call(st, "set", v=777)
    inside = call(s777, "give", to=u, v=1)
    d = comp.toward
    assert d(inside) == 0
    assert 0 < d(s777) < d(s700) < d(st)
