"""The robustness of formulae and the local search on traces (`robust.py`, DESIGN.md Sect. 7.13,
2026-12-18)."""
import random
from fractions import Fraction

from kindhml import robust
from kindhml import syntax as S
from kindhml.builder import parse
from kindhml.extend import premise
from kindhml.fuzz import INT_DOMAIN, Fuzzer, _key
from kindhml.model import System
from kindhml.reference import FormulaEvaluator, Tx
from kindhml.typecheck import check

SOURCE = """
pragma balance real;

contract C {
    real r;
    mapping (address => real) d;

    constructor(real x) { require(x > 0); r = x; }

    function deposit(real v) public { require(v > 0); d[msg.sender] += v; }
    function withdraw(real v) public { require(v > 0 && d[msg.sender] >= v); d[msg.sender] -= v; }
}
property Positive {
    C.r > 0
}
property Withdrawable {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists v : real . << a : C.withdraw(v) >> C.d[a] < old(C.d[a])
}
property Not_all {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists v : real . << a : C.withdraw(v) >> C.d[a] > 0
}
property Large_deposits {
    forall a : address . (is_EOA(a) && C.d[a] > 0) -> C.d[a] * 1000 > C.r
}
"""


def setup(users=2):
    prog = check(parse(SOURCE))[0]
    system = System.make(prog, users)
    return prog, system, Fuzzer(system, "robustness")


def states(fuzzer, n):
    out = []
    while len(out) < n:
        for _, st in fuzzer.traces("robustness"):
            if all(st.constructed.values()):
                out.append(st)
    return out


def test_the_sign_is_the_truth_of_the_bounded_evaluation():
    prog, system, fuzzer = setup()
    ev = FormulaEvaluator(system, INT_DOMAIN)
    rob = robust.Robustness(system)
    rob.numbers = lambda t, st: list(rob.values(t))     # the domains of the evaluator
    for st in states(fuzzer, 300):
        for p in prog.properties:
            assert (rob.rho(p.formula, [st]) > 0) == ev.holds(p.formula, [st]), p.name


def test_a_comparison_gives_its_relative_margin():
    prog, system, fuzzer = setup()
    rob = robust.Robustness(system)
    st = states(fuzzer, 1)[0]
    r = st.fields[("C", "r")]
    assert abs(rob.rho(prog.prop("Positive").formula, [st]) - 1) < 1e-6
    less = S.BinOp("<", S.Field("C", "r"), S.RealLit(Fraction(0)))
    assert rob.rho(less, [st]) < -0.99 and r > 0


def test_numbers_of_a_quantifier_come_from_the_state():
    prog, system, fuzzer = setup()
    rob = robust.Robustness(system)
    st = states(fuzzer, 1)[0]
    st = st.copy()
    st.fields[("C", "r")] = Fraction(5000)
    values = rob.numbers(S.REAL, st)
    assert len(values) <= robust.K
    assert max(values) >= 5000 and min(values) <= 5
    assert all(v > 0 for v in values)


def test_a_trace_knows_its_initial_state_and_replays_to_its_state():
    prog, system, fuzzer = setup()
    ls = robust.LocalSearch(fuzzer, prog.prop("Withdrawable"), None)
    n = 0
    for txs, st in fuzzer.traces("replay"):
        assert txs.st0 is not None
        more = txs + []
        assert more.st0 is txs.st0
        calls, again = ls.replay(txs.st0, txs)
        assert list(calls) == list(txs) and _key(again) == _key(st)
        n += 1
    assert n > 1


def test_scaling_a_sender_multiplies_its_amounts_by_a_power_of_ten():
    prog, system, fuzzer = setup()
    ls = robust.LocalSearch(fuzzer, prog.prop("Withdrawable"), None)
    calls, st = None, None
    for txs, s in fuzzer.traces("scale"):
        calls, st = txs, s
    ls.rnd = random.Random(0)
    scales = 0
    for _ in range(300):
        kind, new_st0, new = ls.move(calls.st0, calls, st)
        if kind != "scale":
            continue
        scales += 1
        ratios = set()
        for old, tx in zip(calls, new):
            assert old.sender == tx.sender
            for name, v in old.args.items():
                if isinstance(v, Fraction) and v != 0 and tx.args[name] != v:
                    ratios.add((tx.sender, tx.args[name] / v))
        assert len(ratios) <= 1             # one sender, one factor
        for _, f in ratios:
            assert f in {Fraction(10) ** k for k in robust.SCALES}
    assert scales > 0


def test_the_local_search_finds_a_counterexample_that_needs_two_magnitudes():
    """Large_deposits fails only where a deposit is at most 1/1000 of the reserve: the random
    numbers of the fuzzer (at most 40) never give one, the moves on amounts do."""
    prog, system, fuzzer = setup()
    prop = prog.prop("Large_deposits")
    ev = FormulaEvaluator(system, INT_DOMAIN)
    ls = robust.LocalSearch(fuzzer, prop, premise(prop))
    found = []
    for _ in range(3000):
        ls.step()
        found += ls.proposals
        ls.proposals = []
        if any(why == "negative" for _, _, why in found):
            break
    bad = [(calls, st) for calls, st, why in found if why == "negative"]
    assert bad
    calls, st = bad[0]
    assert not ev.holds(prop.formula, [st])
    _, again = ls.replay(calls.st0, calls)
    assert _key(again) == _key(st)


def test_the_local_search_is_deterministic():
    def run():
        prog, system, fuzzer = setup()
        prop = prog.prop("Large_deposits")
        ls = robust.LocalSearch(fuzzer, prop, premise(prop))
        for _ in range(500):
            ls.step()
        return [_key(st) for _, st, _ in ls.proposals], dict(ls.stats)
    assert run() == run()


def test_the_cap_of_calls_stops_an_evaluation():
    prog, system, fuzzer = setup()
    rob = robust.Robustness(system, step_cap=1)
    st = states(fuzzer, 1)[0]
    u = system.users[0]
    st = fuzzer.interp.step(st, Tx(u, "C", ("C", "deposit"), {"v": Fraction(3)}))
    try:
        rob.rho(prog.prop("Withdrawable").formula, [st])
    except robust.Budget:
        pass
    else:
        assert False, "no Budget"
    assert rob.negative(prog.prop("Withdrawable").formula, st)  # undecided: checked exactly
