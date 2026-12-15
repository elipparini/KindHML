"""Partial instances of a block of existentials over numbers (`numwit.partial_instances`,
`verify._rounds`, 2026-12-14): one existential fixed to a term of the state, the others left
to the solver; a proof of an instance is one of the property."""

import os

import pytest

from kindhml import kind2, numwit, pretty
from kindhml import verify as V

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PARTIAL = os.path.join(ROOT, "tests", "contracts", "witness", "partial.sol")

try:
    kind2.find_kind2()
    HAVE_KIND2 = True
except FileNotFoundError:
    HAVE_KIND2 = False


def test_the_partial_instances_fix_the_amount_of_the_first_call(monkeypatch):
    program, _ = V.load(PARTIAL)
    found = numwit.partial_instances(program, program.prop("Sell_all"))
    assert [text for text, _ in found] == ["x := r", "x := out"]
    body = pretty.expr(found[0][1].formula)
    assert "exists x:" not in body and "exists y:" in body, body
    assert ".sell(r)" in body, body
    monkeypatch.setattr(numwit, "PARTIAL", False)
    assert numwit.partial_instances(program, program.prop("Sell_all")) == []


PARTIAL_UINT = os.path.join(ROOT, "tests", "contracts", "witness", "partial_uint.sol")


def test_a_uint_existential_gets_natural_terms_only():
    """The int guard term k of add is no term for the uint d; the instance with n has the
    conjunct n >= 0."""
    program, _ = V.load(PARTIAL_UINT)
    found = numwit.partial_instances(program, program.prop("Add_some"))
    assert [text for text, _ in found] == ["d := n"]
    body = pretty.expr(found[0][1].formula)
    assert "n >= 0" in body and "exists e:" in body, body


def _no_direct_proof_of_the_property(monkeypatch):
    """No check of the property itself is decided, only those of its instances (names with
    "__p"), as on lending-amm Liquidation_attack_exists: z3 directly, Kind 2 on free states
    and Kind 2 on the transition system give up on the property."""
    real_direct, real_free = V._direct_check, V._free_run

    def direct(checks, prop, *args, **kwargs):
        if "__p" not in prop.name:
            return "unknown", None, "", None
        return real_direct(checks, prop, *args, **kwargs)

    def free(lustre, names, *args, **kwargs):
        if not any("__p" in n for n in names):
            return "unknown", None, ""
        return real_free(lustre, names, *args, **kwargs)
    monkeypatch.setattr(V, "_direct_check", direct)
    monkeypatch.setattr(V, "_free_run", free)
    monkeypatch.setattr(V, "kind2_search", lambda prop, *a, **k: V.Outcome(
        prop, V.kind2.PropertyResult(prop.name, "unknown"), []))


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_a_partial_instance_proves_the_property(monkeypatch):
    _no_direct_proof_of_the_property(monkeypatch)
    program, _ = V.load(PARTIAL)
    o = V.verify(program, program.prop("Sell_all"), 2, 120)
    assert (o.status, o.method) == ("valid", "invariants"), o.describe()
    assert "for the instance x := r of Sell_all" in o.scope, o.scope


@pytest.mark.kind2
@pytest.mark.skipif(not HAVE_KIND2, reason="Kind 2 not available")
def test_no_partial_instance_proves_a_false_property(monkeypatch):
    _no_direct_proof_of_the_property(monkeypatch)
    program, _ = V.load(PARTIAL)
    o = V.verify(program, program.prop("Sell_more"), 2, 60)
    assert o.status != "valid", o.describe()
