"""Undecided candidates of the fuzzer are checked again in later rounds (`verify._rounds`,
PENDING_MAX): on lending-simple-real Liquidation_attack_any, a candidate took 45-160 s to find
and its exact check about 45 s, more than the fuzzing budget of a round."""

import os
import time

from kindhml import verify as V

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPAY = os.path.join(ROOT, "tests", "contracts", "fuzz", "repay.sol")
PENDING = os.path.join(ROOT, "tests", "contracts", "fuzz", "pending.sol")


def test_an_undecided_candidate_is_refuted_in_a_later_round(monkeypatch):
    """Every first exact check of a state is made undecided, and the other tasks decide
    nothing: only the check again of a kept candidate can refute the property."""
    real = V._free_run
    seen, retried = set(), []

    def free_run(lus, names, budget, solvers=V.FREE_SOLVERS):
        if "at a concrete state" not in lus:
            return "unknown", None, ""
        if lus not in seen:
            seen.add(lus)
            return "unknown", None, ""
        retried.append(lus)
        return real(lus, names, budget, solvers)

    monkeypatch.setattr(V, "_free_run", free_run)
    monkeypatch.setattr(V, "kind2_search", lambda prop, *a, **k: V.Outcome(
        prop, V.kind2.PropertyResult(prop.name, "unknown"), []))
    program, _ = V.load(REPAY)
    o = V.verify(program, program.prop("Never_repaid"), 1, 120)
    assert (o.status, o.method) == ("invalid", "fuzz")
    assert retried


def test_the_checks_again_leave_time_to_the_search(monkeypatch):
    """The exact check of the first candidate never decides (it takes its whole budget, as a
    state where the property holds but the solver gives up): when it is checked again, the
    search of the same round still gets time (PENDING_SHARE), and refutes the property with
    another candidate."""
    real = V._free_run
    hard, events = [], []

    def free_run(lus, names, budget, solvers=V.FREE_SOLVERS):
        if "at a concrete state" not in lus:
            return "unknown", None, ""
        if not hard:
            hard.append(lus)
        if lus == hard[0]:
            events.append(("hard", budget))
            time.sleep(budget)
            return "unknown", None, ""
        return real(lus, names, budget, solvers)

    def repeated(search, fuzzer, end):
        events.append(("search", end - time.time()))
        yield from rep(search, fuzzer, end)

    rep = V._repeated
    monkeypatch.setattr(V, "_free_run", free_run)
    monkeypatch.setattr(V, "_repeated", repeated)
    monkeypatch.setattr(V, "kind2_search", lambda prop, *a, **k: V.Outcome(
        prop, V.kind2.PropertyResult(prop.name, "unknown"), []))
    program, _ = V.load(PENDING)
    o = V.verify(program, program.prop("Small"), 1, 120)
    assert (o.status, o.method) == ("invalid", "fuzz"), o.describe()
    checks = [i for i, (kind, _) in enumerate(events) if kind == "hard"]
    assert len(checks) >= 2, events            # checked, then checked again
    again = checks[1]
    assert again + 1 < len(events) and events[again + 1][0] == "search", events
    assert events[again + 1][1] > 1, events    # the search after it has time
