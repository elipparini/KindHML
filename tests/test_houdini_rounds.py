"""Houdini is one of the tasks of the checks (`verify._rounds`), not a phase before them
(2026-11-09): a property that the fuzzer refutes at once does not wait for it; its progress,
published by the workers of a check (`verify._houdini_pass`), outlives them in the context of
the check (`verify.resume_houdini`), and the next properties of the file go on from it
(`verify._entry`)."""

import os
import subprocess
import sys
import time

import pytest

from kindhml import kind2
from kindhml import verify as V

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TWO = os.path.join(ROOT, "tests", "contracts", "houdini", "two.sol")
CLI = os.path.join(ROOT, "src", "kindHML.py")

try:
    kind2.find_kind2()
    HAVE_KIND2 = True
except FileNotFoundError:
    HAVE_KIND2 = False


def _no_kind2(monkeypatch):
    """Kind 2 on the transition system decides nothing (it would refute Small at once)."""
    monkeypatch.setattr(V, "kind2_search", lambda prop, *a, **k: V.Outcome(
        prop, V.kind2.PropertyResult(prop.name, "unknown"), []))


def _fake(generated, candidates, dropped):
    """A Houdini without programs, for `resume_houdini`."""
    invs = object.__new__(V._Invariants)
    invs.generated = set(generated)
    invs.candidates, invs.dropped, invs.proved = list(candidates), dict(dropped), None
    invs.users, invs._for, invs._done, invs._programs = None, None, set(), []
    invs._initial = set()
    return invs


def test_resume_houdini_takes_only_progress_further_with_the_same_candidates():
    key = ("k",)
    start = (["a", "b"], {}, None, None, None, set(), ["a", "b"])
    ahead = (["a"], {"b": "inductive step (f)"}, None, None, None, set(), ["a", "b"])
    other = (["c"], {"d": "x", "e": "y"}, None, None, None, set(), ["c", "d", "e"])
    context = {key: _fake(["a", "b"], ["a", "b"], {})}
    V.resume_houdini(context, {key: ahead})
    assert context[key].candidates == ["a"]
    V.resume_houdini(context, {key: other})        # other candidates: not taken
    assert context[key].candidates == ["a"]
    V.resume_houdini(context, {key: start})        # behind: not taken
    assert context[key].candidates == ["a"]
    # without an entry: stored, the furthest one kept, and given back by houdini_progress
    context = {}
    for p in (start, ahead, start):
        V.resume_houdini(context, {key: p})
    assert context[(V.STORED, key)] == ahead
    assert V.houdini_progress(context) == {key: ahead}


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_a_refutation_does_not_wait_for_houdini(monkeypatch):
    """Houdini never ends (each pass takes its whole budget): the fuzzer refutes Small in the
    first round, in one process and with two cores."""
    monkeypatch.setattr(V._Invariants, "attempt", lambda self, budget: time.sleep(budget))
    _no_kind2(monkeypatch)
    program, _ = V.load(TWO)
    for cores in (None, 2):
        start = time.time()
        o = V.verify(program, program.prop("Small"), 1, 120, users_mode="exact", cores=cores)
        assert (o.status, o.method) == ("invalid", "fuzz"), o.describe()
        assert time.time() - start < 3 * V.FIRST_BUDGET, (cores, time.time() - start)


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_the_progress_of_a_stopped_worker_serves_the_next_property(monkeypatch):
    """Two cores: the worker of Houdini and of the fuzzer publishes the progress of Houdini
    before the fuzzer refutes Small, and is stopped at that verdict (here no worker reports
    its Houdini at its end); the context of the check keeps the progress, and the check of
    Nonnegative in this process builds the same Houdini from it, already finished."""
    _no_kind2(monkeypatch)
    monkeypatch.setattr(V, "houdini_progress", lambda context: {})
    program, _ = V.load(TWO)
    context: dict = {}
    o = V.verify(program, program.prop("Small"), 1, 120, users_mode="exact", cores=2,
                 context=context)
    assert (o.status, o.method) == ("invalid", "fuzz"), o.describe()
    stored = {k[1]: p for k, p in context.items()
              if isinstance(k, tuple) and k[:1] == (V.STORED,)}
    assert len(stored) == 1, list(context)
    [(key, progress)] = stored.items()
    assert progress[2] is not None, progress        # Houdini finished in the worker
    monkeypatch.undo()

    def attempt(self, budget):
        raise AssertionError("Houdini runs again")

    monkeypatch.setattr(V._Invariants, "attempt", attempt)
    o = V.verify(program, program.prop("Nonnegative"), 1, 120, users_mode="exact",
                 context=context)
    assert o.status == "valid", o.describe()
    invs = context[key]
    assert invs.generated == set(progress[6]) and invs.proved == progress[2]


def _cli(tmp, *options):
    out = subprocess.run([sys.executable, CLI, TWO, "ALL", "1", "60", "--color", "never",
                          "--out_lus", str(tmp), "--out_results", str(tmp), *options],
                         capture_output=True, text=True, timeout=600)
    assert out.returncode == 0, out.stderr
    return out.stdout


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_the_invariant_phase_only_with_its_option(tmp_path):
    """The command line: no phase by default (no line of invariants before the properties),
    each property from scratch with --from_scratch, and the phase with --invariant_phase."""
    for options in ((), ("--from_scratch",)):
        out = _cli(tmp_path, *options)
        assert "invariants:" not in out, out
        assert "Small: invalid" in out and "Nonnegative: valid" in out, out
    out = _cli(tmp_path, "--invariant_phase", "60")
    first = out.splitlines()[0]
    assert "invariants:" in first, out
    assert "Small: invalid" in out and "Nonnegative: valid" in out, out


EARLY = os.path.join(ROOT, "tests", "contracts", "houdini", "early.sol")


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_a_proof_without_invariants_does_not_wait_for_houdini(monkeypatch):
    """Houdini never ends (each pass takes its whole budget) and Kind 2 on the transition
    system decides nothing: Diff, true on every state, is proved on a free state without
    invariants in the first rounds (before 2026-12-03 the proof task waited for Houdini), in
    one process and with two cores; Nonnegative, which needs an invariant, stays undecided."""
    monkeypatch.setattr(V._Invariants, "attempt", lambda self, budget: time.sleep(budget))
    _no_kind2(monkeypatch)
    program, _ = V.load(EARLY)
    for cores in (None, 2):
        start = time.time()
        o = V.verify(program, program.prop("Diff"), 1, 120, users_mode="exact", cores=cores)
        assert (o.status, o.method) == ("valid", "invariants"), o.describe()
        assert time.time() - start < 10 * V.FIRST_BUDGET, (cores, time.time() - start)
    o = V.verify(program, program.prop("Nonnegative"), 1, 20, users_mode="exact")
    assert o.status == "unknown", o.describe()
