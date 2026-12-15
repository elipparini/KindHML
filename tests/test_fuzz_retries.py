"""Retries of a reverted random transaction (`Fuzzer.traces`, `fuzz.RETRIES`, 2026-12-14): a
transaction that reverts is replaced by a new one, so the traces are deeper."""

from kindhml import fuzz
from kindhml.builder import parse
from kindhml.fuzz import Fuzzer
from kindhml.model import System
from kindhml.typecheck import check

STRICT = """
contract E {
    int n;
    constructor() { }
    function inc(int v) public { require(v == 2); n = n + 1; }
    function dec(int v) public { require(v == 3 && n > 0); n = n - 1; }
}
property P { E.n >= 0 }
"""


def depth(source: str, n: int = 50) -> int:
    """The transactions after the constructors, in all the first n traces."""
    f = Fuzzer(System.make(check(parse(source))[0], 1), "t")
    return sum(len(list(f.traces("s"))[-1][0]) - 1 for _ in range(n))


def test_retries_make_deeper_traces(monkeypatch):
    monkeypatch.setattr(fuzz, "RETRIES", 0)
    without = depth(STRICT)
    monkeypatch.setattr(fuzz, "RETRIES", 4)
    assert depth(STRICT) > without

