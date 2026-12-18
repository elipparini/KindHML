"""Proof certificates (CERTIFICATES.md, Sect. 4; option --certificate DIR): each kind of proof of
the tool (Houdini, a check on a free state, Kind 2, instances, combined mode, every number of
users) gives a derivation that the checker (`certcheck.py`) accepts, and altered ones are
rejected."""

import json
import os
import time

import pytest

from kindhml import certcheck, chains
from kindhml import certificate as C
from kindhml import verify as V

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONTRACTS = os.path.join(ROOT, "tests", "contracts")
ASSERT = os.path.join(CONTRACTS, "houdini", "assert.sol")
LOCK = os.path.join(CONTRACTS, "witness", "lock.sol")
PARTIAL = os.path.join(CONTRACTS, "witness", "partial.sol")
POOL = os.path.join(CONTRACTS, "chain", "pool.sol")
ADDITIVITY = os.path.join(ROOT, "contracts", "regression", "additivity.sol")

ENCODING = {"mode": V.DEFAULT_MODE, "expand": list(V.DEFAULT_EXPAND), "lemmas": True}

pytestmark = pytest.mark.kind2


def _certify(tmp_path, path, name, users, timeout=120, users_mode=None, **kwargs):
    """The verdict on the property `name` with --certificate, its certificate written, and the
    checker's answer on it."""
    program, _ = V.load(path)
    prop = program.prop(name)
    o = V.verify(program, prop, users, timeout, certify=True, users_mode=users_mode, **kwargs)
    d = C.write(str(tmp_path / "out"), path, program, prop, o,
                {"users": str(users), "users_mode": users_mode or "combined",
                 "strategy": kwargs.get("strategy", "portfolio")}, ENCODING)
    with open(os.path.join(d, "certificate.json")) as f:
        cert = json.load(f)
    return o, d, cert


def _rules(cert) -> list:
    from kindhml.derivation import nodes
    return [n["rule"] for _, n in nodes(cert["derivation"])]


def _accepted(o, d, cert):
    assert o.status == "valid", o.describe()
    assert cert["kind"] == "proof", cert.get("note")
    status, text, _ = certcheck.check(d, 120, None)
    assert status == "accepted", (o.describe(), text, json.dumps(cert["derivation"])[:2000])
    return text


def test_a_free_state_check_exact(tmp_path):
    o, d, cert = _certify(tmp_path, ASSERT, "NotMinusOne", 2, users_mode="exact")
    _accepted(o, d, cert)
    if o.method == "invariants":
        assert _rules(cert)[:2] == ["F", "H"]


def test_an_inductive_invariant(tmp_path):
    o, d, cert = _certify(tmp_path, ASSERT, "Pos", 2, users_mode="exact")
    assert o.method == "inductive", o.describe()
    _accepted(o, d, cert)
    assert _rules(cert) == ["I", "H"]
    summary = open(os.path.join(d, "summary.txt")).read()
    assert "1 I: the property is one of the invariants" in summary, summary


def test_parameterized_mode(tmp_path):
    o, d, cert = _certify(tmp_path, ASSERT, "NotMinusOne", 3, users_mode="parameterized")
    text = _accepted(o, d, cert)
    assert "every n >=" in text or "with 3 users" in text, text


def test_combined_mode(tmp_path):
    o, d, cert = _certify(tmp_path, ASSERT, "NotMinusOne", 3, users_mode="combined")
    _accepted(o, d, cert)


def test_every_number_of_users(tmp_path):
    o, d, cert = _certify(tmp_path, ASSERT, "NotMinusOne", V.ANY, users_mode="combined")
    text = _accepted(o, d, cert)
    assert _rules(cert)[0] == "A" and "every number of users" in text, text


def test_kind2_strategy(tmp_path):
    o, d, cert = _certify(tmp_path, ASSERT, "Pos", 1, users_mode="exact", strategy="kind2")
    if o.status != "valid":
        pytest.skip(f"Kind 2 alone did not prove Pos: {o.describe()}")
    _accepted(o, d, cert)
    assert _rules(cert) == ["K"]


def test_kind2_with_the_invariants_of_houdini(tmp_path, monkeypatch):
    """NotMinusOne is not k-inductive: Kind 2 proves it with the invariants of Houdini
    asserted (rule K over H); the other proofs are disabled."""
    monkeypatch.setattr(V, "_free_run", lambda *a, **k: ("unknown", None, ""))
    monkeypatch.setattr(V, "_direct_check",
                        lambda *a, **k: ("inapplicable", None, "", None))
    o, d, cert = _certify(tmp_path, ASSERT, "NotMinusOne", 1, users_mode="exact",
                          kind2_invariants="assert")
    _accepted(o, d, cert)
    assert _rules(cert) == ["K", "H"], _rules(cert)


def test_a_method_instance(tmp_path):
    o, d, cert = _certify(tmp_path, LOCK, "Defence_exists", V.ANY, users_mode="combined")
    _accepted(o, d, cert)
    assert _rules(cert)[:3] == ["W", "A", "F"], _rules(cert)


def test_a_numeric_instance(tmp_path):
    o, d, cert = _certify(tmp_path, ADDITIVITY, "P1_true", V.ANY, timeout=300,
                          users_mode="combined")
    _accepted(o, d, cert)
    assert "W" in _rules(cert)


def test_a_partial_instance(tmp_path, monkeypatch):
    from test_partial_witness import _no_direct_proof_of_the_property
    _no_direct_proof_of_the_property(monkeypatch)
    o, d, cert = _certify(tmp_path, PARTIAL, "Sell_all", 2)
    _accepted(o, d, cert)
    rules = _rules(cert)            # combined mode: rule C over the proof from L on
    assert rules[rules.index("W") + 1] == "F", rules


def test_a_chain_instance(tmp_path):
    o, d, cert = _certify(tmp_path, POOL, "Attack_any", V.ANY, timeout=300)
    _accepted(o, d, cert)
    assert "W" in _rules(cert)


def test_the_weakened_premise_of_a_chain(tmp_path):
    program, _ = V.load(POOL)
    prop = program.prop("Attack_any_vacuous")
    context = {}
    V.prove_invariants(program, V.ANY, 120, context)
    start = time.time()
    gen = V._chain_rounds(program, prop, chains.shape(prop), context, V.DEFAULT_MODE,
                          V.DEFAULT_EXPAND, True, True, start, start + 120, None, True)
    try:
        while True:
            next(gen)
    except StopIteration as stop:
        o = stop.value
    d = C.write(str(tmp_path / "out"), POOL, program, prop, o,
                {"users": "any", "users_mode": "combined", "strategy": "portfolio"},
                ENCODING)
    with open(os.path.join(d, "certificate.json")) as f:
        cert = json.load(f)
    _accepted(o, d, cert)


# ------------------------------------------------------------------ altered certificates

def _altered(d, change):
    with open(os.path.join(d, "certificate.json")) as f:
        cert = json.load(f)
    change(cert)
    with open(os.path.join(d, "certificate.json"), "w") as f:
        json.dump(cert, f)


def _houdini(cert):
    from kindhml.derivation import nodes
    return next(n for _, n in nodes(cert["derivation"]) if n["rule"] == "H")


@pytest.fixture(scope="module")
def proof_dir(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("proof")
    o, d, cert = _certify(tmp, ASSERT, "NotMinusOne", 2, users_mode="exact")
    assert o.status == "valid" and cert["kind"] == "proof", o.describe()
    return d


def _fresh_copy(proof_dir, tmp_path):
    import shutil
    d = str(tmp_path / "copy")
    shutil.copytree(proof_dir, d)
    return d


@pytest.mark.parametrize("change, reason", [
    (lambda c: c["request"].update(users="3"), "not with 3 users"),
    (lambda c: c["request"].update(users="any"), "not with every number of users"),
    (lambda c: _houdini(c)["invariants"].append("NoSuchInvariant"), "built"),
    (lambda c: c["obligations"].pop(), "not those of the certificate"),
    (lambda c: c.update(verdict="invalid"), "for the verdict"),
    (lambda c: _houdini(c)["formulas"].update(Pos="true"), "are not those of"),
])
def test_an_altered_proof_is_rejected(proof_dir, tmp_path, change, reason):
    d = _fresh_copy(proof_dir, tmp_path)
    _altered(d, change)
    status, text, _ = certcheck.check(d, 60, None)
    assert status == "rejected" and reason in text, text


def test_an_altered_obligation_is_rejected(proof_dir, tmp_path):
    d = _fresh_copy(proof_dir, tmp_path)
    path = os.path.join(d, "obligations", "1.lus")
    with open(path, "a") as f:
        f.write("\n-- changed\n")
    status, text, _ = certcheck.check(d, 60, None)
    assert status == "rejected" and "differs" in text, text


def test_a_premise_outside_houdini_is_rejected(proof_dir, tmp_path):
    """A check whose premise is not among the invariants of its rule H."""
    d = _fresh_copy(proof_dir, tmp_path)
    with open(os.path.join(d, "certificate.json")) as f:
        cert = json.load(f)
    if cert["derivation"]["rule"] != "F":
        pytest.skip("not a check on a free state")
    h = cert["derivation"]["from"][0]
    dropped = [n for n in h["invariants"] if n in cert["derivation"]["premises"]]
    if not dropped:
        pytest.skip("no premise")
    h["invariants"] = [n for n in h["invariants"] if n not in dropped]
    h["formulas"] = {n: t for n, t in h.get("formulas", {}).items() if n not in dropped}
    # the obligations of the altered certificate, built as the tool would
    files, facts = C.fresh_obligation_files(cert, cert["contract"])
    import shutil
    shutil.rmtree(os.path.join(d, "obligations"))
    os.makedirs(os.path.join(d, "obligations"))
    cert["obligations"] = []
    for name, content, entry in files:
        with open(os.path.join(d, "obligations", name), "w") as f:
            f.write(content)
        cert["obligations"].append({"file": f"obligations/{name}", **entry})
    with open(os.path.join(d, "certificate.json"), "w") as f:
        json.dump(cert, f)
    status, text, _ = certcheck.check(d, 60, None)
    assert status == "rejected" and "not invariants of its rule H" in text, text
