"""The constructors of the random traces (`Fuzzer.traces`, 2026-12-14): a constructor that
calls a contract declared after it reverts in the first pass, and succeeds in the next one;
when the first pass constructs every contract, the traces are those of a single pass."""

from kindhml import fuzz
from kindhml.builder import parse
from kindhml.fuzz import Fuzzer, _key
from kindhml.model import System
from kindhml.typecheck import check

ORDER = """
contract A {
    int x;
    constructor() { B.f(); x = 1; }
}
contract B {
    int y;
    constructor() { y = 1; }
    function f() public { y = 2; }
}
property P { A.x == 1 }
"""

SINGLE = """
pragma balance real;
contract C {
    real r;
    constructor(real r0) { require(r0 >= 1.0); r = r0; }
    function set(real v) public { require(v >= 1.0); r = v; }
}
property Below { r < 3.0 }
"""


def constructed(source: str, n: int = 20) -> int:
    """The traces, of the first n, whose last state has all the contracts constructed."""
    f = Fuzzer(System.make(check(parse(source))[0], 1), "t")
    return sum(all(list(f.traces("s"))[-1][1].constructed.values()) for _ in range(n))


def texts(source: str, n: int = 20) -> list:
    f = Fuzzer(System.make(check(parse(source))[0], 2), "t")
    return [repr(txs) + _key(st) for _ in range(n) for txs, st in [list(f.traces("s"))[-1]]]


def test_a_constructor_is_tried_again_after_the_contract_it_calls(monkeypatch):
    assert constructed(ORDER) == 20
    monkeypatch.setattr(fuzz, "CTOR_PASSES", False)
    assert constructed(ORDER) == 0


def test_one_pass_draws_the_same_traces(monkeypatch):
    with_passes = texts(SINGLE)
    monkeypatch.setattr(fuzz, "CTOR_PASSES", False)
    assert texts(SINGLE) == with_passes
