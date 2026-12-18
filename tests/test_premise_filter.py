"""The test of the premise before the exact checks of the fuzz task (`extend.premise_test`,
`verify._rounds`, 2026-12-17): a state where the premise of the property is false is no
counterexample, so it gets no exact check."""

from kindhml import extend
from kindhml.builder import parse
from kindhml.fuzz import Fuzzer
from kindhml.model import System
from kindhml.reference import Tx
from kindhml.typecheck import check

SOURCE = """
pragma balance real;

contract C {
    real n;
    mapping (address => real) t;

    constructor() { }

    function set(real v) public { require(v >= 0); n = v; }
    function give(address to, real v) public { require(v > 0); t[to] += v; }
}
property Given_at_7 {
    forall a : address . (is_EOA(a) && C.n == 7 && C.t[a] > 0) ->
    exists v : real . << a : C.set(v) >> C.n > old(C.n)
}
property Numeric_premise {
    forall x : real . (C.n == x) -> C.n >= 0
}
property Ratio {
    forall a : address . (C.t[a] / C.n > 1) -> C.n >= 0
}
property No_premise {
    C.n >= 0
}
"""


def setup():
    prog = check(parse(SOURCE))[0]
    system = System.make(prog, 2)
    fuzzer = Fuzzer(system, "premise-filter")
    _, st = fuzzer.constructed("premise-filter")
    u = system.users[0]

    def call(s, proc, **args):
        nxt = fuzzer.interp.step(s, Tx(u, "C", ("C", proc), args))
        assert not nxt.revert
        return nxt
    return prog, system, st, u, call


def test_the_test_is_false_exactly_outside_the_premise():
    prog, system, st, u, call = setup()
    test = extend.premise_test(prog.prop("Given_at_7"), system)
    assert test is not None
    s7 = call(st, "set", v=7)
    assert not test(st) and not test(s7)
    assert test(call(s7, "give", to=u, v=1))


def test_no_test_without_premise_or_with_a_quantifier_over_numbers():
    prog, system, *_ = setup()
    assert extend.premise_test(prog.prop("No_premise"), system) is None
    # the evaluator bounds the quantifier over x: its result would not be exact
    assert extend.premise_test(prog.prop("Numeric_premise"), system) is None


def test_a_division_by_zero_keeps_the_state():
    prog, system, st, u, call = setup()
    test = extend.premise_test(prog.prop("Ratio"), system)
    assert test is not None
    s = call(st, "give", to=u, v=1)        # C.n == 0: the ratio is unspecified
    assert test(s)
    assert not test(call(s, "set", v=1))   # 1 / 1 > 1 is false for every address
