"""Counterexample certificates (CERTIFICATES.md, Sect. 3; option --certificate DIR, 2026-12-18):
the checker (`certcheck.py`) accepts the certificates of the tool, found by `reach`, by the
fuzzer and by Kind 2, and rejects altered ones."""
import json
import os

import pytest

from kindhml import certcheck
from kindhml import certificate as C
from kindhml import invariants
from kindhml import verify as V
from kindhml.model import System
from kindhml.reference import Tx, initial_state

SOURCE = """
contract Bank {
    mapping (address => int) funds;
    address owner;
    bool open;

    constructor() {
        owner = msg.sender;
        open = false;
    }

    function deposit() public payable {
        require(msg.value > 0);
        funds[msg.sender] = funds[msg.sender] + msg.value;
    }

    function allow() public {
        require(msg.sender == owner);
        open = true;
    }

    function withdraw(int amount) public {
        require(amount > 0);
        require(amount <= funds[msg.sender]);
        require(open);
        funds[msg.sender] = funds[msg.sender] - amount;
        msg.sender.transfer(amount);
    }
}
property Liquidity {
    forall addr : address .
    forall n : int .
    (n >= 0 && n <= Bank.funds[addr]) ->
    exists f : method .
    exists args : calldataargs .
    (<< addr : Bank . f(args) $ 0 >>
        Bank.funds[addr] == old(Bank.funds[addr]) - n
        && balance[addr] == old(balance[addr] + n))
}
property Withdrawable {
    forall addr : address .
    Bank.funds[addr] > 0 ->
    exists f : method .
    exists args : calldataargs .
    << addr : Bank . f(args) $ 0 >> Bank.funds[addr] < old(Bank.funds[addr])
}
"""

ENCODING = {"mode": V.DEFAULT_MODE, "expand": list(V.DEFAULT_EXPAND), "lemmas": True}


class _Outcome:
    """The fields of `verify.Outcome` that `certificate.write` reads."""
    status = "invalid"

    def __init__(self, cert):
        self.certificate = cert

    def describe(self):
        return "Withdrawable: invalid (by hand)"


def _contract(tmp_path, name="Liquidity"):
    path = tmp_path / "bank.sol"
    path.write_text(SOURCE)
    program, _ = V.load(str(path))
    return str(path), program, program.prop(name)


def _by_hand(tmp_path):
    """A certificate written by hand: u2 constructs the bank, u1 deposits 1 (initial balance
    1); withdrawals are not allowed, so Withdrawable is false for addr = u1 (by the
    enumeration of the calls of u1)."""
    path, program, prop = _contract(tmp_path, "Withdrawable")
    system = System.make(program, 2)
    st0 = initial_state(system, {"u1": 1}, 0)
    txs = [Tx("u2", "Bank", ("Bank", "constructor")),
           Tx("u1", "Bank", ("Bank", "deposit"), {}, 1)]
    cert = C.counterexample(system, st0, txs, "by hand")
    cert["refutation"] = {"method": "enumeration"}
    d = C.write(str(tmp_path / "out"), path, program, prop, _Outcome(cert),
                {"users": "2", "users_mode": "exact", "strategy": "portfolio"}, ENCODING)
    return d, path


def _altered(d, change):
    with open(os.path.join(d, "certificate.json")) as f:
        cert = json.load(f)
    change(cert)
    with open(os.path.join(d, "certificate.json"), "w") as f:
        json.dump(cert, f)


def test_the_certificate_by_hand_is_accepted(tmp_path):
    d, _ = _by_hand(tmp_path)
    status, text, _ = certcheck.check(d, 30, None)
    assert status == "accepted", text
    assert "Withdrawable fails with 2 users" in text
    summary = open(os.path.join(d, "summary.txt")).read()
    assert "balance[u1] = 1" in summary and "u1 : Bank.deposit() $ 1" in summary


@pytest.mark.parametrize("change, reason", [
    (lambda c: c["transactions"].pop(), "does not reach the recorded final state"),
    (lambda c: c["initial"]["balance"].update(u1=0), "does not reach the recorded final"),
    (lambda c: c["initial"]["balance"].update(u2=-1), "negative"),
    (lambda c: c["final"]["fields"]["Bank.funds"].update(u1=2), "does not reach"),
    (lambda c: c["transactions"][1].update(sender="u3"), "outside the system"),
    (lambda c: c["refutation"].update(method="none"), "no refutation"),
    (lambda c: c.update(extension={"lemma": "7.6", "need": 1, "balance": 0,
                                   "idle": ["u1"]}), "not idle"),
    (lambda c: c["request"].update(users="3"), "does not answer the request"),
])
def test_an_altered_certificate_is_rejected(tmp_path, change, reason):
    d, _ = _by_hand(tmp_path)
    _altered(d, change)
    status, text, _ = certcheck.check(d, 30, None)
    assert status == "rejected" and reason in text, text


def test_a_changed_contract_is_rejected(tmp_path):
    d, path = _by_hand(tmp_path)
    with open(path, "a") as f:
        f.write("\n// changed\n")
    status, text, _ = certcheck.check(d, 30, None)
    assert status == "rejected" and "has changed" in text, text


def _certified(tmp_path, **kwargs):
    path, program, prop = _contract(tmp_path)
    o = V.verify(program, prop, 2, 60, users_mode="exact", certify=True, **kwargs)
    assert o.status == "invalid", o.describe()
    d = C.write(str(tmp_path / "out"), path, program, prop, o,
                {"users": "2", "users_mode": "exact", "strategy": "portfolio"}, ENCODING)
    return o, d


def test_reach_gives_an_accepted_certificate(tmp_path):
    o, d = _certified(tmp_path)
    status, text, _ = certcheck.check(d, 60, None)
    assert status == "accepted", (o.describe(), text)
    assert o.initial is not None


def test_the_fuzzer_gives_an_accepted_certificate(tmp_path, monkeypatch):
    # without `reach` (its program has no property, so it never decides), the fuzzer
    # finds the counterexample
    monkeypatch.setattr(invariants.Checks, "reach_check",
                        lambda self, target: "node main () returns (); let tel")
    o, d = _certified(tmp_path)
    assert o.method in ("fuzz", "extend"), o.describe()
    assert "initial state:" in o.describe()
    status, text, _ = certcheck.check(d, 60, None)
    assert status == "accepted", (o.describe(), text)


def test_kind2_gives_an_accepted_certificate(tmp_path):
    o, d = _certified(tmp_path, strategy="kind2")
    assert o.method.startswith("kind2"), o.describe()
    status, text, _ = certcheck.check(d, 60, None)
    assert status == "accepted", (o.describe(), text)
