"""The check that an instance implies its property (`instances.py`, rule W of the proof
certificates): it accepts the instances that the tool builds (`witness`, `numwit`, `chains`,
`fuzz.weakened`) and rejects the implications that its rules do not justify."""

import os
from dataclasses import replace

import pytest

from kindhml import chains, fuzz, instances, numwit, witness
from kindhml import syntax as S
from kindhml import verify as V
from kindhml.builder import parse
from kindhml.fuzz import Fuzzer
from kindhml.model import System
from kindhml.typecheck import check

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONTRACTS = os.path.join(ROOT, "tests", "contracts")

SOURCE = """
contract C {
    int r;
    uint u;
    mapping (address => int) d;
    constructor() { r = 0; }
    function inc() public { r = r + 1; }
    function add(uint x) public { r = r + x; }
    function setd(int x) public { d[msg.sender] = x; }
}
property Phi_old { forall a : address . exists y : int . << a : C.inc() >> r == y + 1 }
property Psi_old { forall a : address . << a : C.inc() >> r == old(r) + 1 }
property Phi_late { forall a : address . exists v : int . << a : C.inc() >> r == v }
property Psi_late { forall a : address . << a : C.inc() >> r == r }
property Psi_const { forall a : address . << a : C.inc() >> r == 5 }
property Phi_capture { exists y : int . forall b : address . d[b] == y }
property Psi_capture { forall b : address . d[b] == d[b] }
property Phi_uint { exists z : uint . r == z }
property Psi_uint_bare { r == r }
property Psi_uint { r >= 0 && r == r }
property Psi_uint_var { exists w : uint . r == w }
property Psi_uint_int_var { exists w : int . r == w }
property Phi_call { forall a : address . exists f : method . exists args : calldataargs .
    << a : C.f(args) >> r >= 0 }
property Psi_call_int { forall a : address . << a : C.add(r) >> r >= 0 }
property Psi_call_uint { forall a : address . << a : C.add(u) >> r >= 0 }
property Psi_call_two { forall a : address .
    (<< a : C.add(u) >> r >= 0) || (<< a : C.inc() >> r >= 0) }
property Phi_noargs { forall a : address . exists f : method . << a : C.f() >> r >= 0 }
property Psi_noargs { forall a : address . << a : C.inc() >> r >= 0 }
property Phi_neg { (exists y : int . r == y) -> r == 0 }
property Psi_neg { r == 5 -> r == 0 }
property Phi_conj { r == 0 && u == 0 }
property Psi_conj { r == 0 }
property Psi_conj_more { u == 1 && (r == 0 && u == 0) }
property Psi_false { false }
property Psi_true { true }
property Phi_addr { exists b : address . d[b] == 0 }
property Psi_addr { exists c : address . d[c] == 0 && r == 0 }
property Psi_addr_contract { d[C] == 0 }
"""


@pytest.fixture(scope="module")
def crafted():
    return check(parse(SOURCE))[0]


def _implies(program, psi: str, phi: str):
    return instances.implies(program.prop(psi).formula, program.prop(phi).formula, program)


@pytest.mark.parametrize("psi, phi", [
    ("Psi_old", "Phi_old"),             # y := r, old(r) under the modality
    ("Psi_const", "Phi_late"),          # v := 5: a rigid term at any depth
    ("Psi_uint", "Phi_uint"),           # z := r with the conjunct r >= 0
    ("Psi_uint_var", "Phi_uint"),
    ("Psi_call_uint", "Phi_call"),      # f := add, args := (u)
    ("Psi_call_two", "Phi_call"),       # a disjunction of instances
    ("Psi_noargs", "Phi_noargs"),
    ("Psi_conj_more", "Phi_conj"),      # a conjunct added
    ("Psi_false", "Phi_conj"),
    ("Psi_false", "Phi_call"),
    ("Psi_addr", "Phi_addr"),           # b := c, introduced by rule (4)
    ("Phi_call", "Phi_call"),
])
def test_accepted(crafted, psi, phi):
    assert _implies(crafted, psi, phi) is None


@pytest.mark.parametrize("psi, phi", [
    ("Psi_late", "Phi_late"),           # r after inc is not a value at the existential
    ("Psi_capture", "Phi_capture"),     # d[b] names the b bound inside
    ("Psi_uint_bare", "Phi_uint"),      # r may be negative
    ("Psi_uint_int_var", "Phi_uint"),   # w may be negative
    ("Psi_call_int", "Phi_call"),       # an int argument of a uint parameter
    ("Psi_neg", "Phi_neg"),             # no instantiation at a negative position
    ("Psi_conj", "Phi_conj"),           # a conjunct dropped
    ("Psi_true", "Phi_conj"),
    ("Psi_addr_contract", "Phi_addr"),  # no address terms
    ("Phi_old", "Psi_old"),             # the converse
])
def test_rejected(crafted, psi, phi):
    assert _implies(crafted, psi, phi) is not None


def _calls(e, f):
    """e with each modality m that calls a procedure replaced by f(m)."""
    if isinstance(e, S.Modal) and isinstance(e.proc, S.ProcConst):
        return f(e)
    return instances._map(e, lambda _, x: _calls(x, f))


def test_no_constructor_and_no_wrong_arity(crafted):
    psi = crafted.prop("Psi_call_uint").formula
    phi = crafted.prop("Phi_call").formula
    ctor = _calls(psi, lambda m: replace(m, proc=S.ProcConst("C", S.CONSTRUCTOR), args=()))
    assert instances.implies(ctor, phi, crafted) is not None
    arity = _calls(psi, lambda m: replace(m, args=m.args + m.args))
    assert instances.implies(arity, phi, crafted) is not None


# ------------------------------------------------------------ the instances of the tool

def _path(*parts):
    return os.path.join(ROOT, *parts)


@pytest.mark.parametrize("path, name", [
    (_path("contracts", "lending-simple-real", "lending_simple_real.sol"),
     "Liquidation_defence_exists"),
    (_path("contracts", "lending-real", "lending_real.sol"), "Liquidation_defence"),
    (os.path.join(CONTRACTS, "witness", "lock.sol"), "Defence_exists"),
    (os.path.join(CONTRACTS, "witness", "uint.sol"), "Revertible"),
])
def test_method_instances(path, name):
    program, _ = V.load(path)
    prop = program.prop(name)
    found = witness.instances(program, prop)
    assert found
    for text, inst in found:
        assert instances.implies(inst.formula, prop.formula, program) is None, text


def test_disjunctive_instances():
    program, _ = V.load(os.path.join(CONTRACTS, "witness", "cases.sol"))
    prop = program.prop("Defence_cases")
    pool = dict(witness.choices(program, prop, witness.MAX_POOL, extended=True))
    _, inst = witness.instance(prop, [("price(1)", pool["price(1)"]),
                                      ("price((d[a] * r))", pool["price((d[a] * r))"])], "D")
    assert instances.implies(inst.formula, prop.formula, program) is None


@pytest.mark.parametrize("path, name", [
    (_path("contracts", "regression", "additivity.sol"), "P1_true"),
    (_path("contracts", "regression", "division.sol"), "P1_true"),
    (os.path.join(CONTRACTS, "witness", "numwit.sol"), "Uint_true"),
    (os.path.join(CONTRACTS, "witness", "numwit.sol"), "Old_true"),
])
def test_numeric_instances(path, name):
    program, _ = V.load(path)
    prop = program.prop(name)
    found = numwit.instances(program, prop, Fuzzer(System.make(program, 2), "t1"))
    assert found
    for text, inst in found:
        assert instances.implies(inst.formula, prop.formula, program) is None, text


def _without_domain(e):
    """e without its conjuncts t >= 0 (the domains of uint existentials)."""
    if isinstance(e, S.BinOp) and e.op == "&&" and isinstance(e.left, S.BinOp) \
            and e.left.op == ">=" and e.left.right == S.IntLit(0):
        return _without_domain(e.right)
    return instances._map(e, lambda _, x: _without_domain(x))


def test_a_uint_instance_without_its_domain_is_rejected():
    program, _ = V.load(os.path.join(CONTRACTS, "witness", "numwit.sol"))
    prop = program.prop("Uint_true")
    _, inst = numwit.instances(program, prop, Fuzzer(System.make(program, 2), "t1"))[0]
    bare = _without_domain(inst.formula)
    assert bare != inst.formula
    assert instances.implies(bare, prop.formula, program) is not None


@pytest.mark.parametrize("path, name", [
    (os.path.join(CONTRACTS, "witness", "partial.sol"), "Sell_all"),
    (os.path.join(CONTRACTS, "witness", "partial_uint.sol"), "Add_some"),
])
def test_partial_instances(path, name):
    program, _ = V.load(path)
    prop = program.prop(name)
    found = numwit.partial_instances(program, prop)
    assert found
    for text, inst in found:
        assert instances.implies(inst.formula, prop.formula, program) is None, text


def test_chain_instances():
    program, _ = V.load(os.path.join(CONTRACTS, "chain", "pool.sol"))
    prop = program.prop("Attack_any")
    search = chains.Search(program, prop, chains.shape(prop))
    procs = {p.name: p for p in program.contract("Pool").procs}
    for seq, env, args in [
            ((procs["setPrice"], procs["liquidate"], procs["setPrice"]), {"a": "u1", "b": "u2"},
             [{"q": 1}, {"b": "u2", "v": 1}, {"q": 1}]),
            ((procs["setPrice"], procs["setPrice"], procs["setPrice"]), {}, None)]:
        text, inst = search.instance(seq, env, args)
        assert instances.implies(inst.formula, prop.formula, program) is None, text
        weak = fuzz.weakened(inst.formula)
        assert instances.implies(weak, prop.formula, program) is None, text
    assert instances.implies(fuzz.weakened(prop.formula), prop.formula, program) is None


def test_chain_instances_on_two_contracts():
    program, _ = V.load(os.path.join(CONTRACTS, "chain", "pool_two.sol"))
    prop = program.prop("Attack_any")
    search = chains.Search(program, prop, chains.shape(prop))
    oracle = program.contract("Oracle").proc("set")
    pool = {p.name: p for p in program.contract("Pool").procs}
    text, inst = search.instance((oracle, pool["liquidate"], oracle), {"a": "u1", "b": "u2"},
                                 [{"q": 1}, {"b": "u2", "v": 1}, {"q": 1}])
    assert instances.implies(inst.formula, prop.formula, program) is None, text
