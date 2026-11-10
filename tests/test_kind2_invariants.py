"""The invariants proved by Houdini in the program of Kind 2 on the transition system
(`verify.lustre_for`, option --kind2_invariants, 2026-11-09): with the premise of Houdini's
steps as an assertion, k-induction proves a property that holds in the states satisfying the
invariants, and BMC finds the same counterexamples; as a property, Kind 2 proves the premise
by induction (in 0.3 s, with k = 2 in its numbering). In the rounds, the program of Kind 2
gets them once Houdini has ended, also in a lane of its own, whose run the end of Houdini in
the proof lane stops."""

import os
import time

import pytest

from kindhml import kind2
from kindhml import verify as V
from kindhml.invariants import Checks
from kindhml.invgen import candidates as templates

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILE = os.path.join(ROOT, "tests", "contracts", "houdini", "assert.sol")

try:
    kind2.find_kind2()
    HAVE_KIND2 = True
except FileNotFoundError:
    HAVE_KIND2 = False



def needs_kind2(f):
    return pytest.mark.kind2(pytest.mark.skipif(not HAVE_KIND2,
                                                reason="Kind 2 not available")(f))


def _program():
    program, _ = V.load(FILE)
    return program, [program.prop(n) for n in ("Entries", "Total", "Pos")]


_PROVED: dict = {}


def _proved(program, ghost: bool, users: int = 2):
    """The invariants that Houdini proves (with Kind 2), as `_rounds` gives them to Kind 2.
    Not a subset chosen by hand: Pos is not inductive relative to Entries and Total alone,
    which say nothing about d[null] (address quantifiers exclude null); Houdini also proves
    generated candidates on it."""
    if ghost not in _PROVED:
        invs = V._entry({}, program, users, V.DEFAULT_MODE, V.DEFAULT_EXPAND, True, True,
                        ghost)
        while invs.proved is None:
            invs.attempt(60)
        assert {"Entries", "Total", "Pos"} <= set(invs.proved), invs.dropped
        assert invs.users <= users
        _PROVED[ghost] = V.proved_formulas(program, True, invs.proved)
    return _PROVED[ghost]


def _status(lus: str, name: str, args, timeout: float = 10, cex: bool = False):
    out = kind2.run(lus, timeout, extra_args=args, solver="z3", cex=cex)
    res = next((p for p in out.properties if p.name == name), None)
    return res, out


def test_proved_formulas_rebuild_the_invariants_from_their_names():
    program, declared = _program()
    generated = list(templates(program))[:3]
    names = ["_lemma_balances_nonnegative", "Total", "Entries"] + [r.name for r in generated]
    out = V.proved_formulas(program, True, names)
    by_name = {r.name: r for r in out}
    assert "_lemma_balances_nonnegative" not in by_name          # a lemma of every system
    assert by_name["Total"] == program.prop("Total") and "Entries" in by_name
    for r in out:
        if r.name in {g.name for g in generated}:
            assert r.formula == next(g for g in generated if g.name == r.name).formula
    # without the invariants of the user, the declared ones are no candidates
    assert {r.name for r in V.proved_formulas(program, False, names)} <= {g.name
                                                                      for g in generated}


@pytest.mark.parametrize("ghost", [False, True])
def test_the_premise_is_in_the_program_of_kind2(ghost):
    program, assumed = _program()
    prop = program.prop("NotMinusOne")
    plain = V.lustre_for(program, prop, 2, ghost_sums=ghost)
    asserted = V.lustre_for(program, prop, 2, ghost_sums=ghost, assumed=assumed)
    as_property = V.lustre_for(program, prop, 2, ghost_sums=ghost, assumed=assumed,
                               assume_as="property")
    def asserts(lus):
        return sum(1 for line in lus.splitlines() if line.lstrip().startswith("assert "))
    assert asserts(asserted) == asserts(plain) + 1
    assert V.HOUDINI_PROPERTY not in asserted and V.HOUDINI_PROPERTY in as_property
    # the program without invariants is the one of before
    assert plain == V.lustre_for(program, prop, 2, ghost_sums=ghost, assumed=())


@pytest.mark.parametrize("ghost", [False, True])
@needs_kind2
def test_the_premise_decides_by_induction(ghost):
    program, _ = _program()
    assumed = _proved(program, ghost)
    prop = program.prop("NotMinusOne")
    lus = V.lustre_for(program, prop, 2, ghost_sums=ghost)
    res, out = _status(lus, prop.name, V.LIGHT_ENGINES)
    assert res is None or res.status != "valid", out.raw[-2000:]
    lus = V.lustre_for(program, prop, 2, ghost_sums=ghost, assumed=assumed)
    res, out = _status(lus, prop.name, V.LIGHT_ENGINES)
    assert res is not None and res.status == "valid", (out.errors, out.raw[-2000:])
    lus = V.lustre_for(program, prop, 2, ghost_sums=ghost, assumed=assumed,
                       assume_as="property")
    res, out = _status(lus, V.HOUDINI_PROPERTY, V.LIGHT_ENGINES, 60)
    assert res is not None and res.status == "valid", (out.errors, out.raw[-2000:])
    res, out = _status(lus, prop.name, V.LIGHT_ENGINES, 60)
    assert res is not None and res.status == "valid", (out.errors, out.raw[-2000:])


@pytest.mark.parametrize("ghost", [False, True])
@needs_kind2
def test_the_premise_keeps_the_counterexamples(ghost):
    """BMC finds a counterexample of the same length (without the lemma, which BMC cannot
    prove: Kind 2 then stops at the counterexample)."""
    program, _ = _program()
    prop = program.prop("Small")
    found = []
    for a in ((), _proved(program, ghost)):
        lus = V.lustre_for(program, prop, 2, ghost_sums=ghost, assumed=a, lemmas=False)
        res, out = _status(lus, prop.name, ["--enable", "BMC"], 30, cex=True)
        assert res is not None and res.status == "invalid", (out.errors, out.raw[-2000:])
        found.append(res.k)
    assert found[0] == found[1], found


@needs_kind2
def test_a_run_of_kind2_stops_when_asked():
    program, _ = _program()
    prop = program.prop("NotMinusOne")
    lus = V.lustre_for(program, prop, 2)
    start = time.time()
    out = kind2.run(lus, 120, extra_args=V.LIGHT_ENGINES, solver="z3",
                    stop=lambda: time.time() > start + 3)
    assert out.stopped and not out.timed_out, out.errors
    assert time.time() - start < 15
    o = V.kind2_search(prop, lus, 120, V.LIGHT_ENGINES, "auto",
                       stop=lambda: time.time() > start + 6)
    assert o.stopped and o.status == "unknown", o.describe()
    assert time.time() - start < 30


@needs_kind2
def test_the_rounds_give_kind2_the_invariants(monkeypatch):
    """Only Kind 2 can decide (the checks on free states have no invariants, and the property
    holds): with BMC and k-induction, it proves the property once Houdini has ended, in one
    process and in a lane of its own (two cores: the proof lane ends Houdini while Kind 2
    runs, and stops that run); without the option, it does not."""
    monkeypatch.setattr(Checks, "premises", lambda self, prop, invariants: [[]])
    program, _ = _program()
    prop = program.prop("NotMinusOne")
    for cores in (None, 2):
        o = V.verify(program, prop, 1, 120, users_mode="exact", cores=cores,
                     extra_args=V.LIGHT_ENGINES, kind2_invariants="assert")
        assert o.status == "valid" and o.method.startswith("kind2"), (cores, o.describe())
    o = V.verify(program, prop, 1, 20, users_mode="exact", cores=2,
                 extra_args=V.LIGHT_ENGINES)
    assert o.status != "valid", o.describe()
