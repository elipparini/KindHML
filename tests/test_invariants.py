"""Invariant-assisted checks (`invariants.py`, `verify.verify` with strategy portfolio)."""

import os
import re
from fractions import Fraction

import pytest

from kindhml import kind2
from kindhml import lustre as L
from kindhml import verify as V
from kindhml import invgen, pretty
from kindhml import syntax as S
from kindhml.builder import parse
from kindhml.errors import KindHMLError
from kindhml.concrete import state_from_values
from kindhml.fuzz import Fuzzer, distance, has_witness, locations
from kindhml.model import System
from kindhml.reference import FormulaEvaluator, initial_state
from kindhml.typecheck import check
from kindhml import invariants as invariants_module
from kindhml.invariants import Checks, cases, constant, hoist, state_fields, state_values

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POOL = os.path.join(ROOT, "tests", "contracts", "swap_pool.sol")

try:
    kind2.find_kind2()
    HAVE_KIND2 = True
except FileNotFoundError:
    HAVE_KIND2 = False


def checks():
    program, _ = V.load(POOL)
    return program, Checks(program, 2, "inline", ("address", "method"))


def test_candidates_include_the_balance_lemma():
    _, c = checks()
    assert list(c.candidates) == ["_lemma_balances_nonnegative", "Inv", "Small_reserves"]


def test_only_relevant_invariants_are_assumed():
    """The balance lemma (over balance) does not concern Swap_reversibility."""
    program, c = checks()
    prop = c.fenc.prop(program.prop("Swap_reversibility"), L.Var("s"))
    assert "Pool_r1" in state_fields(prop) and "balance" not in state_fields(prop)
    assert c.relevant(prop, list(c.candidates)) == ["Inv", "Small_reserves"]


def test_premises_direct_then_transitive():
    """In the AMM, the swaps share fields with Nonnegative only; Shares is connected to them
    through `supply`, which occurs in Nonnegative."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "amm-real", "amm_real.sol"))
    c = Checks(program, 2, "inline", ("address", "method"))
    invariants = c.axioms + ["Nonnegative", "Shares"]
    assert c.premises(program.prop("Swap_reversibility"), invariants) == \
        [["Nonnegative"], ["Nonnegative", "Shares"]]


def test_programs_have_no_transition_system():
    program, c = checks()
    step, about = c.step_check(["Inv"])
    for lus in (step, c.property_check(program.prop("Swap_reversibility"), ["Inv"])[0]):
        main = lus[lus.index("node main"):]
        assert "pre" not in main and "->" not in main.replace("=>", "")
    # one step property per procedure, constructor included
    assert sorted(about) == [f"step_Inv__Pool_{p}" for p in
                             ("constructor", "init", "swap0", "swap1", "transfer0")]


def test_cases_through_implications():
    a, b, c_ = L.Var("a"), L.Var("b"), L.Var("c")
    assert cases(L.op("=>", a, L.op("and", b, c_))) == [L.op("=>", a, b), L.op("=>", a, c_)]
    assert cases(L.op("and", L.op("=>", a, b), c_)) == [L.op("=>", a, b), c_]


def test_property_split_into_cases(monkeypatch):
    """Swap_reversibility quantifies over the addresses but null: one case per user (with
    the sender Pool, the transaction reverts, and its case simplifies to true). With the
    reduction by symmetry (the default), the cases of u1 and u2 are the same up to a renaming
    of the users, and only that of u1 is checked."""
    program, c = checks()
    _, names = c.property_check(program.prop("Swap_reversibility"), ["Inv"], split=True)
    assert names == ["Swap_reversibility"]
    monkeypatch.setattr(invariants_module, "SYMMETRY", False)
    _, names = c.property_check(program.prop("Swap_reversibility"), ["Inv"], split=True)
    assert names == ["Swap_reversibility__0", "Swap_reversibility__1"]
    _, names = c.property_check(program.prop("Swap_reversibility"), ["Inv"])
    assert names == ["Swap_reversibility"]


def test_sum_of_a_mapping():
    """sum(m): typed as the values of m, encoded as the sum of the fields of the record,
    evaluated by the reference interpreter."""
    program, _ = V.load(os.path.join(ROOT, "tests", "contracts", "reals.sol"))
    prop = program.prop("Shares_total")
    assert isinstance(prop.formula.left, S.SumMap) and prop.formula.real
    c = Checks(program, 2, "inline", ("address", "method"))
    text = L.render(c.fenc.prop(prop, L.Var("s")))
    assert "(((s.Pool_share.k_null + s.Pool_share.k_Pool) + s.Pool_share.k_u1)" in text
    st = initial_state(c.enc.system, {})
    st.fields[("Pool", "share")]["u1"] = Fraction(3, 2)
    st.fields[("Pool", "total")] = Fraction(3, 2)
    assert FormulaEvaluator(c.enc.system, range(2)).holds(prop.formula, [st])
    with pytest.raises(KindHMLError, match="mapping to numbers"):
        check(parse("contract C { int x; } property R { sum(x) == 0 }"))


def test_invariant_templates():
    """The generated candidates include the invariants written by hand for the AMM."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "amm-real", "amm_real.sol"))
    texts = invgen.templates(program)
    for t in ("AMM.r0 >= 0", "(AMM.r0 > 0) == (AMM.r1 > 0)", "sum(AMM.minted) == AMM.supply",
              "forall _u : address . !is_EOA(_u) -> AMM.minted[_u] == 0",
              "AMM.minted[null] == 0"):
        assert t in texts, t
    assert len(invgen.candidates(program)) == len(texts)      # all well typed


def test_address_templates():
    """An address field against null and the contracts, also under a boolean field: price-bet
    Winnability needs player_has_joined -> player != null for every number of users."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "price-bet", "price-bet.sol"))
    texts = invgen.templates(program)
    for t in ("Bet.player != null", "Bet.player != Bet", "Bet.player == null",
              "Bet.player_has_joined -> Bet.player != null",
              "(!Bet.player_has_joined) -> Bet.player != Bet"):
        assert t in texts, t
    assert len(invgen.candidates(program)) == len(texts)      # all well typed


def test_templates_of_two_address_fields():
    """Two address fields compared, also under a boolean field: two-donatees needs
    started -> p1 != p2 (join requires msg.sender != p1), which Houdini proves."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "regression", "two-donatees.sol"))
    texts = invgen.templates(program)
    for t in ("TwoDonatee.p1 != TwoDonatee.p2",
              "TwoDonatee.started -> TwoDonatee.p1 != TwoDonatee.p2",
              "(!TwoDonatee.started) -> TwoDonatee.p1 != TwoDonatee.p2"):
        assert t in texts, t
    assert len(invgen.candidates(program)) == len(texts)      # all well typed
    keys = [("addr_ne2", "a", "b"), ("addr_if2", "g", True, "a", "b")]
    assert invgen.minimize(keys) == [("addr_ne2", "a", "b")]


def test_invariant_definitions():
    """An assignment f = e / d under the conditions G gives G && d != 0 -> f * d == e."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "lending-real", "lending_real.sol"))
    texts = invgen.templates(program)
    assert ("((Lending.sc0 > (0)) && Lending.sc0 != 0) -> Lending.xr0 * Lending.sc0 == "
            "(Lending.res0 + (Lending.ssdebt * Lending.idx))") in texts
    assert "((Lending.sc0 == (0))) -> Lending.xr0 == (1)" in texts


def test_generated_candidates_filtered_by_reachable_states():
    """r0 <= 1 is false in reachable states of the pool (deposits of any size)."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "amm-real", "amm_real.sol"))
    alive, n, keys = invgen.generate(program, Fuzzer(System.make(program, 2), seed="test"), 1.0)
    texts = {pretty.expr(r.formula) for r in alive}
    assert "(sum(minted) == supply)" in texts and "(r0 <= 1.0)" not in texts
    assert 0 < len(alive) < n


def test_minimize_keeps_the_strongest():
    f, g = "C.f", "C.g"
    keys = [("ge", f, Fraction(0)), ("gt", f), ("ge", f, Fraction(1)), ("le", g, Fraction(2)),
            ("le", g, Fraction(1)), ("pimp", f, g), ("peq", f, g), ("sum_eq", "C.m", f),
            ("sum_le", "C.m", f), ("null_eq", "C.m"), ("null_ge", "C.m")]
    assert invgen.minimize(keys) == [("ge", f, Fraction(1)), ("le", g, Fraction(1)),
                                     ("peq", f, g), ("sum_eq", "C.m", f), ("null_eq", "C.m")]
    # addresses: a, b address fields, j a boolean field
    a, b, j = "C.a", "C.b", "C.j"
    keys = [("addr", a), ("addr_if", j, True, a, "null"), ("addr_if", j, False, a, "C"),
            ("addr_eq", b, "C"), ("addr", b), ("addr_if", j, True, b, "D"), ("addr_ne", b, "D")]
    assert invgen.minimize(keys) == [("addr", a), ("addr_if", j, False, a, "C"),
                                     ("addr_eq", b, "C")]
    # f == 0 -> g == 0 by g > 0 -> f > 0 when g >= 0; kept when the sign of g is unknown
    assert invgen.minimize([("zimp", f, g), ("pimp", g, f), ("ge", g, Fraction(0))]) == \
        [("pimp", g, f), ("ge", g, Fraction(0))]
    assert invgen.minimize([("zimp", f, g), ("pimp", g, f)]) == [("zimp", f, g), ("pimp", g, f)]


def test_zero_templates():
    """In amm_real_v3 the reserves can be negative, and Deposit_reversibility needs that an
    empty pool has no reserves: supply == 0 -> r0 == 0 (and the same for r1)."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "amm-real", "amm_real_v3.sol"))
    texts = invgen.templates(program)
    assert "AMM.supply == 0 -> AMM.r0 == 0" in texts
    assert "AMM.supply == 0 -> AMM.r1 == 0" in texts
    assert len(invgen.candidates(program)) == len(texts)      # all well typed


def test_hoist_universal_quantifiers():
    x, y, a = L.Var("x"), L.Var("y"), L.Var("a")
    inputs = []
    e = L.op("=>", a, L.Quant("forall", (("x", "real"),),
                              L.op("or", L.Quant("exists", (("y", "real"),), y), x)))
    assert hoist(e, inputs) == L.op("=>", a, L.op("or", L.Quant("exists", (("y", "real"),), y), x))
    assert inputs == [("x", "real")]
    # not under a negation, nor in the premise of an implication
    inputs = []
    e = L.op("=>", L.Quant("forall", (("x", "real"),), x), L.neg(L.Quant("forall", (("y", "real"),), y)))
    assert hoist(e, inputs) == e and inputs == []


def test_fuzzer_reaches_constructed_states():
    program, c = checks()
    f = Fuzzer(c.enc.system, seed="test")
    states = [st for _ in range(30) for _, st in f.traces()]
    assert any(all(st.constructed.values()) for st in states)
    assert all(not st.revert for st in states)


def test_fuzzer_candidates_and_witnesses():
    program, c = checks()
    f = Fuzzer(c.enc.system, seed="test")
    found = f.candidates(program.prop("Swap_takes_everything"), 5)
    assert found and all(all(st.constructed.values()) for _, st in found)
    assert not has_witness(program.prop("Swap_reversibility").formula)
    amm, _ = V.load(os.path.join(ROOT, "contracts", "amm-real", "amm_real.sol"))
    assert has_witness(amm.prop("Swap_additivity").formula)        # exists v12, v3
    assert has_witness(amm.prop("Arbitrage_exists").formula)       # exists x
    assert not has_witness(amm.prop("Slippage").formula)


def test_fuzzer_guided_by_a_counterexample_to_induction():
    """The counterexample to induction of Liquidation_attack (lending-simple-int, 2 users) is
    unreachable (no T0 in the wallets and reserves), but the search guided by it reaches a
    state that violates the property; random traces almost never satisfy its premise."""
    program, _ = V.load(os.path.join(ROOT, "contracts", "lending-simple-int",
                                      "lending_simple_int.sol"))
    c = Checks(program, 2, "inline", ("address", "method"))
    values = {"s.Lending_oracle": "A_u1", "s.Lending_p1": 2, "s.Lending_res0": 0,
              "s.Lending_c0.k_u2": 1, "s.Lending_c1.k_u1": 1, "s.Lending_debt.k_u1": 1,
              "s.constructed_Lending": True}
    known: set = set()
    st = state_from_values(values, c.enc.system, c.enc, known=known)
    target = {loc: v for loc, v in locations(st).items() if loc in known}
    assert target[("Lending", "debt", "u1")] == 1 and target[("Lending", "oracle")] == "u1"
    assert ("Lending", "w0", "u1") not in target and distance(st, target) == 0
    f = Fuzzer(c.enc.system, seed="test")
    found = f.guided(program.prop("Liquidation_attack"), target, 5, limit=1)
    assert found
    txs, end = found[0]
    assert all(end.constructed.values()) and any(tx.method[1] == "borrow" for tx in txs)


def test_state_values_of_a_counterexample():
    cex = [{"name": "main", "streams": [
        {"name": "s.Pool_r0", "instantValues": [[0, {"num": 3, "den": 2}]]},
        {"name": "s.Pool_t0.k_u1", "instantValues": [[0, {"num": 0, "den": 1}]]},
        {"name": "s.constructed_Pool", "instantValues": [[0, True]]},
        {"name": "t.sender", "instantValues": [[0, "A_u1"]]}]}]
    values = state_values(cex)
    assert values == {"s.Pool_r0": L.Real(Fraction(3, 2)), "s.Pool_t0.k_u1": L.Real(Fraction(0)),
                      "s.constructed_Pool": L.TRUE}
    assert constant("A_u1") == L.Var("A_u1") and constant(4) == L.Int(4)


def test_refuted_after_an_expanded_address_argument(tmp_path):
    """An address argument is expanded (A1), so it is not an input of the counterexample:
    the call is run with every address (a default 0 was not an address)."""
    path = tmp_path / "c.sol"
    path.write_text("contract C { mapping (address => int) m;"
                    " function set(address b) public { m[b] = 1; } }\n"
                    "invariant Zero { forall u : address . m[u] == 0 }\n")
    program, _ = V.load(str(path))
    c = Checks(program, 2, "inline", ("address", "method"))
    contract = program.contracts[0]
    proc = contract.proc("set")
    cex = [{"name": "main", "streams": [
        {"name": "s.constructed_C", "instantValues": [[0, True]]}]}]
    assert c.refuted_after(cex, ["Zero"], contract, proc) == {"Zero"}


def test_step_has_one_input_per_numeric_variable(tmp_path):
    """The value and the numeric arguments of the call are inputs of the step once, outside
    the expanded address quantifiers: inside them, they had one input per copy, and
    `refuted_after` read one copy only (lending-int: a nonzero value for the constructor, which
    is not payable, so every replay reverted and Houdini dropped all generated candidates)."""
    path = tmp_path / "c.sol"
    path.write_text("contract C { int x; constructor(address o, int s) { require(s > 0); x = s; }"
                    " function f(int n, address a) public { x = n; } }\n"
                    "invariant Small { x <= 1 }\n")
    program, _ = V.load(str(path))
    c = Checks(program, 3, "inline", ("address", "method"), ghost_sums=True)
    contract = program.contracts[0]
    for proc, names in ((contract.procs[0], ["q___arg_s", "q___value"]),
                        (contract.proc("f"), ["q___arg_n", "q___value"])):
        (lus, _, _), = c.step_conj_checks(["Small"], only=(contract, proc))
        inputs = set(re.findall(r"\bq___[A-Za-z0-9_]+", lus))
        assert sorted(q.rsplit("_", 1)[0] for q in inputs) == names, inputs


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_first_houdini_pass_runs():
    """A pass of FIRST_BUDGET seconds, the first round of `verify`, decides steps (they take
    about 0.5 s on the swap pool); it used to start none."""
    program, _ = V.load(POOL)
    invs = V._entry({}, program, 2, V.DEFAULT_MODE, V.DEFAULT_EXPAND, False, True)
    invs.attempt(V.FIRST_BUDGET)
    assert invs._done or invs.dropped


def test_houdini_drops_undecided_candidates_of_the_file_later(monkeypatch):
    """Steps that no solver decides (faked): a pass of less than DECLARED_STUCK_AFTER seconds
    keeps the candidates of the file, a longer one drops them as undecided, and Houdini then
    ends with the lemmas only (before 2026-12-03 it never ended)."""
    monkeypatch.setattr(V, "_free_run_cex", lambda *a, **k: ("unknown", None, "z3", False))
    monkeypatch.setattr(V, "_free_run_all", lambda *a, **k: ({}, False))
    program, _ = V.load(POOL)
    invs = V._entry({}, program, 2, V.DEFAULT_MODE, V.DEFAULT_EXPAND, False, True)
    declared = list(invs.candidates)
    assert declared and not invs.generated
    invs.attempt(V.DECLARED_STUCK_AFTER / 2)
    assert invs.proved is None and invs.candidates == declared and not invs.dropped
    invs.attempt(2 * V.DECLARED_STUCK_AFTER)
    assert invs.proved == list(invs.checks.axioms), invs.proved
    assert invs.dropped == {n: "undecided" for n in declared}


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_portfolio_on_the_swap_pool():
    """Inv is proved (inductive, or by Kind 2 if Houdini needs more than its first budget),
    Small_reserves is dropped, Swap_reversibility is proved on a free state under Inv,
    Swap_takes_everything is refuted. Without an invariant phase before the properties, Houdini
    runs in the rounds of the properties; its passes start programs from the first round."""
    program, _ = V.load(POOL)
    context = {}
    out = {r.name: V.verify(program, r, 2, 60, context=context) for r in program.properties}
    assert out["Inv"].status == "valid", out["Inv"].describe()
    assert (out["Swap_reversibility"].status, out["Swap_reversibility"].method) == \
        ("valid", "invariants")
    assert out["Swap_takes_everything"].status == "invalid"
    assert out["Small_reserves"].status == "invalid"
    invs = next(v for v in context.values() if isinstance(v, V._Invariants))
    declared = [n for n in invs.proved if n not in invs.generated]
    assert declared == ["_lemma_balances_nonnegative", "Inv"]
    assert invs.dropped["Small_reserves"].startswith("inductive step")


UNGUARDED = os.path.join(ROOT, "tests", "contracts", "houdini", "unguarded.sol")


def test_unguarded_variants_of_the_declared_invariants(monkeypatch):
    """With several contracts, each declared invariant has a variant without guard; none with
    KINDHML_UNGUARD=0, nor without the invariants of the file."""
    program, _ = V.load(UNGUARDED)
    declared = V._declared(program, True)
    assert [r.name for r in declared if r.invariant] == [
        "Backed", "Positive", "Either",
        "Backed__unguarded", "Positive__unguarded", "Either__unguarded"]
    c = Checks(S.Program(program.contracts, declared, program.balance_type), 1, "inline",
               ("address", "method"))
    assert c.guard_of("Backed") == ("Ledger", "Pool", "Bank")
    assert c.guard_of("Either") == ("Pool", "Bank")
    assert c.guard_of("Backed__unguarded") == ()
    assert not any(r.invariant for r in V._declared(program, False))
    monkeypatch.setattr(invariants_module, "UNGUARD", False)
    assert [r.name for r in V._declared(program, True) if r.invariant] == [
        "Backed", "Positive", "Either"]


def _houdini(program, users=2):
    invs = V._entry({}, program, users, V.DEFAULT_MODE, V.DEFAULT_EXPAND, False, True)
    for _ in range(5):
        if invs.proved is not None:
            break
        invs.attempt(120)
    assert invs.proved is not None, invs.dropped
    return invs


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_houdini_proves_an_invariant_inductive_only_without_its_guard(monkeypatch):
    """Backed is proved through its unguarded variant; the variant of Positive fails
    initiation, that of Either a step; Positive and Either are proved with their guards.
    Without the variants, Backed is dropped at the step of the constructor of Pool."""
    program, _ = V.load(UNGUARDED)
    invs = _houdini(program)
    assert "Backed__unguarded" in invs.proved and invs.holds("Backed"), invs.dropped
    assert "Backed" not in invs.assumed()           # implied by its variant
    assert invs.dropped.get("Positive__unguarded") == "initiation", invs.dropped
    assert invs.dropped.get("Either__unguarded", "").startswith("inductive step"), invs.dropped
    assert {"Positive", "Either"} <= set(invs.proved)
    monkeypatch.setattr(invariants_module, "UNGUARD", False)
    invs = _houdini(program)
    assert invs.dropped.get("Backed", "").startswith("inductive step"), invs.dropped
    assert not invs.holds("Backed")


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_unguarded_variants_in_parameterized_mode():
    """With sums as state variables and the cutoff of the steps: the initiation of a variant
    is a step of Houdini, with its own cutoff; Backed is proved through its variant, for every
    number of users from the users of the invariants on."""
    program, _ = V.load(UNGUARDED)
    context = {}
    cut = V.cutoff_of(context, program, V.DEFAULT_MODE, V.DEFAULT_EXPAND, False, True)
    assert "step initiation of Backed__unguarded" in cut.checks, cut.checks
    invs = V._entry(context, program, cut.steps, V.DEFAULT_MODE, V.DEFAULT_EXPAND, False, True,
                    True)
    for _ in range(5):
        if invs.proved is not None:
            break
        invs.attempt(120)
    assert invs.proved is not None and invs.holds("Backed"), invs.dropped
    assert 1 <= invs.users <= cut.steps


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_an_invariant_row_is_valid_by_its_unguarded_variant(monkeypatch):
    """The row of Backed with 2 users is inductive: its variant is proved (Kind 2 on the
    transition system, which proves it too, is left out)."""
    monkeypatch.setattr(V, "kind2_search", lambda prop, *a, **k: V.Outcome(
        prop, V.kind2.PropertyResult(prop.name, "unknown"), []))
    program, _ = V.load(UNGUARDED)
    o = V.verify(program, program.prop("Backed"), 2, 120)
    assert (o.status, o.method) == ("valid", "inductive"), o.describe()
