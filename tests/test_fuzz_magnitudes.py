"""Magnitudes of the random real numbers of the fuzzer (`Fuzzer._start`, `Fuzzer.number`,
`fuzz.MAGNITUDE`, 2026-12-17): the traces of a stream alternate; the even ones are those of
the fuzzer without magnitudes, in the odd ones a real number not taken from the state is
sometimes multiplied by a power of ten, so that the states have amounts of different orders."""

from fractions import Fraction

from kindhml import fuzz
from kindhml import syntax as S
from kindhml.builder import parse
from kindhml.fuzz import Fuzzer
from kindhml.model import System
from kindhml.typecheck import check

REAL_SOURCE = """
pragma balance real;

contract C {
    real n;
    real m;
    constructor() { }
    function set(real v) public { n = v; }
    function add(real v) public { require(v <= n); m = m + v; }
}
property P { C.n >= 0 }
"""

INT_SOURCE = REAL_SOURCE.replace("pragma balance real;", "").replace("real", "int")


def fuzzer(source: str) -> Fuzzer:
    return Fuzzer(System.make(check(parse(source))[0], 2), "magnitudes")


def traces(f: Fuzzer, k: int) -> list:
    """The transactions and final states of the next k traces of the stream "t"."""
    out = []
    for _ in range(k):
        last = None
        for txs, st in f.traces("t"):
            last = (txs, st)
        out.append((repr(last[0]), repr(last[1])))
    return out


def test_even_traces_are_those_without_magnitudes(monkeypatch):
    monkeypatch.setattr(fuzz, "MAGNITUDE", 0)
    plain = traces(fuzzer(REAL_SOURCE), 30)
    monkeypatch.setattr(fuzz, "MAGNITUDE", 0.4)
    mixed = traces(fuzzer(REAL_SOURCE), 60)
    assert mixed[0::2] == plain
    assert mixed[1::2] != plain


def test_odd_traces_have_numbers_of_several_magnitudes(monkeypatch):
    monkeypatch.setattr(fuzz, "MAGNITUDE", 0.4)
    f = fuzzer(REAL_SOURCE)
    assert f.alternates
    xs = []
    for i in range(400):
        f._start("n")
        xs += [(i % 2, f.number(S.REAL)) for _ in range(5)]
    odd = [x for i, x in xs if i == 1]
    even = [x for i, x in xs if i == 0]
    assert any(x > 40 for x in odd)
    assert any(0 < x < Fraction(1, 4) for x in odd)
    assert all(0 <= x <= 40 and (4 * x).denominator == 1 for x in even)


def test_integer_programs_are_not_changed(monkeypatch):
    monkeypatch.setattr(fuzz, "MAGNITUDE", 0.4)
    f = fuzzer(INT_SOURCE)
    assert not f.alternates
    with_magnitudes = traces(f, 30)
    monkeypatch.setattr(fuzz, "MAGNITUDE", 0)
    assert traces(fuzzer(INT_SOURCE), 30) == with_magnitudes
