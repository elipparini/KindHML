"""Parser and type checker tests."""

import csv
import glob
import os

import pytest

from kindhml import pretty
from kindhml import syntax as S
from kindhml import verify as V
from kindhml.builder import parse
from kindhml.errors import KindHMLError
from kindhml.typecheck import check

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALL_FILES = sorted(glob.glob(os.path.join(ROOT, "contracts", "*", "*.sol")))
FAMILIES = sorted(os.path.dirname(p)
                  for p in glob.glob(os.path.join(ROOT, "contracts", "*", V.SPEC)))

BANK = """
contract Bank {
    mapping (address => int) funds;
    function deposit() public payable { funds[msg.sender] += msg.value; }
    function withdraw(uint amount) public {
        require(amount <= funds[msg.sender]);
        funds[msg.sender] -= amount;
        msg.sender.transfer(amount);
    }
}
"""


def checked(properties: str, contract: str = BANK) -> S.Program:
    program, _ = check(parse(contract + properties))
    return program


def formula(property_body: str, contract: str = BANK) -> str:
    program = checked("property R { " + property_body + " }", contract)
    return pretty.expr(program.properties[0].formula)


def rejects(property_body: str, message: str, contract: str = BANK):
    with pytest.raises(KindHMLError, match=message):
        checked("property R { " + property_body + " }", contract)


@pytest.mark.parametrize("path", ALL_FILES, ids=os.path.basename)
def test_benchmarks_typecheck(path):
    program, _ = V.load(path)
    assert V.tasks(program)


def test_benchmarks_outside_families_have_groundtruth():
    for path in ALL_FILES:
        if os.path.dirname(path) not in FAMILIES:
            program, _ = V.load(path)
            missing = [r.name for r in program.properties if r.groundtruth is None]
            assert not missing, (path, missing)


@pytest.mark.parametrize("family", FAMILIES, ids=os.path.basename)
def test_family_groundtruth_covers_the_tasks(family):
    """groundtruth.csv has exactly one row per task (contract, property) of the family, and the
    ground truth is only there (not in @groundtruth comments of the .hml files)."""
    with open(os.path.join(family, V.GROUNDTRUTH), newline="") as f:
        rows = [(r["contract"], r["property"]) for r in csv.DictReader(f)]
    assert len(rows) == len(set(rows)), "duplicate rows"
    tasks = [(os.path.basename(p), r.name)
             for p in sorted(glob.glob(os.path.join(family, "*.sol")))
             for r in V.tasks(V.load(p)[0])]
    assert sorted(rows) == sorted(tasks)
    for path in glob.glob(os.path.join(family, "*.hml")):
        assert "@groundtruth" not in open(path).read(), path


# ---------------------------------------------------------------- families

def write_family(folder, files):
    for name, text in files.items():
        (folder / name).write_text(text)


FAMILY = {
    "c.sol": "contract C { int x; function inc() public { x = x + 1; } }",
    "c_v2.sol": "contract C { int x; function inc() public { x = x - 1; } }",
    V.SPEC: "invariant Pos { x >= 0 }\n"
            "property Inc { forall a : address . << a : C.inc() >> x > old(x) }\n",
    "c_v2.hml": "property Inc { forall a : address . << a : C.inc() >> x < old(x) }\n"
                "property Extra { true }\n",
    V.GROUNDTRUTH: "contract,property,expected,note\n"
                   "c.sol,Pos,true,\nc.sol,Inc,true,\n"
                   "c_v2.sol,Pos,false,decreases\nc_v2.sol,Inc,unknown,\n",
}


def test_family_spec_override_and_groundtruth(tmp_path):
    write_family(tmp_path, FAMILY)
    base, _ = V.load(str(tmp_path / "c.sol"))
    assert [(r.name, r.groundtruth) for r in base.properties] == [("Pos", True), ("Inc", True)]
    v2, _ = V.load(str(tmp_path / "c_v2.sol"))
    assert [(r.name, r.groundtruth) for r in v2.properties] == [
        ("Pos", False), ("Inc", None), ("Extra", None)]
    assert "<" in pretty.expr(v2.prop("Inc").formula)


def test_family_lemmas_are_not_tasks(tmp_path):
    write_family(tmp_path, {**FAMILY, V.LEMMAS_FILE: "invariant Help { x >= 0 }"})
    program, _ = V.load(str(tmp_path / "c.sol"))
    help_ = program.prop("Help")
    assert help_.lemma and help_.invariant and help_.groundtruth is None
    assert [r.name for r in V.tasks(program)] == ["Pos", "Inc"]
    assert [r.name for r in V.select_properties(program, "ALL")] == ["Pos", "Inc"]
    program, _ = V.load(str(tmp_path / "c.sol"), lemmas=False)
    assert program.prop("Help") is None


def test_family_lemma_must_be_an_invariant(tmp_path):
    write_family(tmp_path, {**FAMILY, V.LEMMAS_FILE: "property Help { true }"})
    with pytest.raises(KindHMLError, match="not an invariant"):
        V.load(str(tmp_path / "c.sol"))


def test_family_contract_has_no_properties(tmp_path):
    write_family(tmp_path, {**FAMILY, "c.sol": FAMILY["c.sol"] + " property R { true }"})
    with pytest.raises(KindHMLError, match="has no properties"):
        V.load(str(tmp_path / "c.sol"))


def test_family_errors_name_the_spec_file(tmp_path):
    write_family(tmp_path, {**FAMILY, V.SPEC: "property Bad {\n  y > 0 }"})
    with pytest.raises(KindHMLError, match=r"spec\.hml, line 2"):
        V.load(str(tmp_path / "c.sol"))


# ---------------------------------------------------------------- parsing

def test_implicit_constructor():
    c = checked("").contracts[0]
    assert c.procs[0].name == S.CONSTRUCTOR and c.procs[0].params == ()


def test_compound_assignment_desugared():
    deposit = checked("").contracts[0].proc("deposit")
    assert isinstance(deposit.body, S.Assign)
    assert isinstance(deposit.body.value, S.BinOp) and deposit.body.value.op == "+"


def test_quantifier_and_modality_bodies_extend_right():
    assert formula("forall a : address . a != null -> << a : Bank . deposit() $ 1 >> "
                   "funds[a] > 0 && !lastReverted") == (
        "(forall a:address. ((a != null) -> (<< a : Bank.deposit() $ 1 >> "
        "((funds[a] > 0) && !lastReverted))))")


def test_block_increase_in_modality():
    assert formula("forall a : address . forall n : uint . "
                   "<< a : Bank . deposit() $ 1 @ n + 1 >> true") == (
        "(forall a:address. (forall n:uint. (<< a : Bank.deposit() $ 1 @ (n + 1) >> true)))")


def test_implication_is_right_associative():
    assert formula("true -> false -> true") == "(true -> (false -> true))"


def test_groundtruth_comment_attaches_to_next_property():
    program = parse(BANK + """
        // @groundtruth: True
        property A { true }
        property B { true }
        /* @groundtruth: False */ property C { true }
        property D_false { true }
        // @groundtruth: True
        property E_false { true }""")
    assert [r.groundtruth for r in program.properties] == [True, None, False, False, True]


def test_syntax_error_has_position():
    with pytest.raises(KindHMLError, match="line 2"):
        parse("contract C {\n  int x = }")


# ---------------------------------------------------------------- resolution

def test_balance_forms():
    assert formula("balance > 0 && balance[this] == Bank.balance") == (
        "((balance[Bank] > 0) && (balance[Bank] == balance[Bank]))")


def test_old_moves_one_level_up():
    program = checked("property R { forall a : address . << a : Bank . deposit() $ 1 >> "
                      "funds[a] == old(funds[a]) + 1 }")
    modal = program.properties[0].formula.body
    assert isinstance(modal, S.Modal) and isinstance(modal.proc, S.ProcConst)


def test_method_variable_and_args():
    program = checked("property R { forall f : method . forall x : calldataargs . "
                      "f != withdraw -> << null : Bank . f(x) $ 0 >> true }")
    modal = program.properties[0].formula.body.body.right
    assert modal.proc == S.QVar("f", S.METHOD) and modal.args == (S.QVar("x", S.ARGS),)


def test_method_variable_without_args():
    checked("property R { exists f : method . << null : Bank . f() $ 0 >> true }")


# ---------------------------------------------------------------- errors

def test_old_at_depth_zero():
    rejects("funds[null] == old(funds[null])", "scope of a modality")


def test_old_too_deep():
    rejects("<< null : Bank . deposit() $ 1 >> old(old(balance)) > 0", "scope of a modality")


def test_sender_in_property_A6():
    rejects("msg.sender == null", "A6")


def test_args_in_two_modalities():
    """A record of arguments may be used in several modalities (A7 dropped on 2026-10-29)."""
    checked("property R { forall f : method . forall x : calldataargs . "
            "<< null : Bank . f(x) $ 0 >> << null : Bank . f(x) $ 0 >> true }")


def test_procedure_named_transfer():
    """`D.transfer(5)` is an ether transfer: it would never call D's procedure transfer."""
    contract = """
contract D {
    int n;
    function transfer(int a) public { n = n + a; }
}
contract C {
    function f() public { D.transfer(5); }
}
"""
    rejects("true", "'transfer' is reserved", contract)


# ---------------------------------------------------------------- guards of divisions (A3)

def guarded(property_body: str):
    """The resolved formula of a property, and the warnings on its divisions."""
    program, warnings = check(parse(BANK + "property R { " + property_body + " }"))
    return program.properties[0].formula, [w for w in warnings if "(A3)" in w]


def is_guard(e, divisor: str) -> bool:
    """e is `divisor != 0 -> ...`."""
    return (isinstance(e, S.BinOp) and e.op == "->" and isinstance(e.left, S.BinOp)
            and e.left.op == "!=" and pretty.expr(e.left.left) == divisor
            and isinstance(e.left.right, S.IntLit) and e.left.right.value == 0)


def test_unguarded_division_gets_a_guard():
    f, warnings = guarded("forall a : int . forall b : int . a / b > 1")
    assert is_guard(f.body.body, "b") and len(warnings) == 1


def test_guarded_divisions_unchanged():
    for body in ("forall a : int . forall b : int . b > 0 -> a / b > 1",
                 "forall a : int . forall b : int . (b != 0 && a > 0) -> a % b >= 0",
                 "forall a : int . forall b : int . 0 < b && a / b > 1",
                 "forall a : int . a / 2 > 1"):
        f, warnings = guarded(body)
        assert warnings == [] and pretty.expr(f).count("!= 0") == body.count("!= 0"), body


def test_division_in_a_label_guards_the_modality():
    f, warnings = guarded("forall b : int . << null : Bank . withdraw(10 / b) $ 0 >> true")
    assert is_guard(f.body, "b") and isinstance(f.body.right, S.Modal) and len(warnings) == 1


def test_guard_does_not_cross_a_modality():
    f, warnings = guarded("forall b : int . b != 0 -> << null : Bank . deposit() $ 1 >>"
                          " funds[null] / b > 0")
    assert is_guard(f.body.right.body, "b") and len(warnings) == 1


def test_division_under_old_guarded_in_its_state():
    f, warnings = guarded("<< null : Bank . deposit() $ 1 >> old(10 / funds[null]) > 0")
    guard = f.body
    assert isinstance(guard, S.BinOp) and guard.op == "->" and isinstance(guard.left.left, S.Old)
    assert len(warnings) == 1


def test_wrong_number_of_arguments():
    rejects("<< null : Bank . withdraw() $ 0 >> true", "requires 1 argument")


def test_unknown_contract():
    rejects("<< null : Bnak . deposit() $ 0 >> true", "unknown contract")


def test_unknown_procedure():
    rejects("<< null : Bank . foo() $ 0 >> true", "neither a procedure")


def test_type_mismatch():
    rejects("funds[null] == true", "cannot compare")


def test_map_index_must_be_address():
    rejects("funds[1] > 0", "type address")


def test_quantified_name_clash():
    rejects("forall funds : int . true", "clashes")


def test_lastreverted_in_contract():
    with pytest.raises(KindHMLError, match="only occur in properties"):
        checked("", "contract C { bool b; function f() public { b = lastReverted; } }")


def test_assign_to_parameter():
    with pytest.raises(KindHMLError, match="only fields can be assigned"):
        checked("", "contract C { function f(int x) public { x = 1; } }")


def test_assign_whole_mapping():
    with pytest.raises(KindHMLError, match="whole mapping"):
        checked("", "contract C { mapping(address => int) m; function f() public { m = 1; } }")


# ---------------------------------------------------------------- reals

POOL = """
contract P {
    real r;
    int n;
    mapping (address => real) m;
    function f(real x, int k) public payable { r = x + k; m[msg.sender] = 1; n = k; }
}
"""


def test_int_converted_to_real():
    assert formula("r + n > 1 && r == 2", POOL) == "(((r + real(n)) > 1.0) && (r == 2.0))"
    assert formula("n + 1 > 1", POOL) == "((n + 1) > 1)"


def test_real_literals():
    assert formula("r > -0.25 && m[null] < 1.5", POOL) == "((r > -0.25) && (m[null] < 1.5))"


def test_real_quantifier():
    assert formula("forall x : real . x * x >= 0", POOL) == "(forall x:real. ((x * x) >= 0.0))"


def test_real_division_flag():
    program = checked("property R { r / 2 == n / 2 }", POOL)
    eq = program.properties[0].formula
    assert eq.real and eq.left.real and not eq.right.arg.real    # real(n div 2)


def test_mod_on_reals():
    rejects("r % 2 == 0", "not defined on reals", POOL)


def test_real_into_int():
    with pytest.raises(KindHMLError, match="type int, found real"):
        checked("", "contract C { int n; function f(real x) public { n = x; } }")


def test_integer_division_converted_to_real_warns():
    _, warnings = check(parse("contract C { real r; function f(int a) public { r = a / 2; } }"))
    assert any("integer division converted to real" in w for w in warnings)


def test_real_value_needs_real_balances():
    rejects("<< null : P.f(1, 1) $ 0.5 >> true", "type int, found real", POOL)
    program = checked("property R { << null : P.f(1, 1) $ 0.5 >> balance > 0.25 }",
                      "pragma balance real;" + POOL)
    assert program.balance_type == S.REAL


def test_amounts_are_real_with_real_balances():
    with pytest.raises(KindHMLError, match="type int, found real"):
        checked("", "pragma balance real; contract C { int x; function f() public payable"
                    " { x = msg.value; } }")


def test_invariant_declaration():
    program = checked("invariant I { forall a : address . funds[a] >= 0 } property R { true }")
    assert [(r.name, r.invariant) for r in program.properties] == [("I", True), ("R", False)]


def test_invariant_without_modalities():
    with pytest.raises(KindHMLError, match="contains a modality"):
        checked("invariant I { << null : Bank.deposit() $ 1 >> true }")


def test_bad_pragma():
    for text in ("pragma balance bool;", "pragma value real;"):
        with pytest.raises(KindHMLError, match="only pragmas"):
            checked("", text + " contract C { }")


# ---------------------------------------------------------------- Solidity syntax of contracts

def body_of(contract: str, proc: str = "f") -> S.Stmt:
    """The resolved body of procedure `proc` of the contract `C`."""
    return checked("", contract).contract("C").proc(proc).body


def test_solidity_statements():
    """`;` ends simple statements, not blocks or conditionals; an empty block is skip; the
    branches of `if` may be single statements."""
    body = body_of("contract C { int x; int y; function f(int c) public {"
                   " if (c > 0) x = 1; else { y = 2; x = 3; } {} } }")
    assert isinstance(body, S.Seq) and len(body.stmts) == 2
    branch = body.stmts[0]
    assert isinstance(branch, S.If) and isinstance(branch.then, S.Assign)
    assert isinstance(branch.orelse, S.Seq) and isinstance(body.stmts[1], S.Skip)
    assert isinstance(body_of("contract C { function f() public {} }"), S.Skip)


@pytest.mark.parametrize("text", [
    "contract C { int x; function f() public { x = 1 } }",           # no ';'
    "contract C { int x function f() public { x = 1; } }",           # field without ';'
    "contract C { function f() public { skip } }",
    "contract C { int x; function f() public { (x = 1; x = 2) } }",
    "contract C { int x; function f() public { if (true) { x = 1; }; } }",
    "pragma balance real contract C { }",
])
def test_old_statement_syntax_is_rejected(text):
    with pytest.raises(KindHMLError, match="syntax error"):
        parse(text)


CALLS = """
contract D { int n; function g(int a) public payable { n = a; } }
contract C { function f() public payable { %s } }
"""


def test_call_with_value_option():
    call = body_of(CALLS % "D.g{value: msg.value}(5);")
    assert isinstance(call, S.Call) and call.proc == "g"
    assert isinstance(call.value, S.Value) and call.args == (S.IntLit(5),)
    assert body_of(CALLS % "D.g(5);").value == S.IntLit(0)


@pytest.mark.parametrize("call, message", [
    ("D.g(5) $ 1;", "syntax error"),
    ("D.g{gas: 1}(5);", "unsupported call option 'gas'"),
    ("msg.sender.transfer{value: 1}(1);", "transfer takes no call options"),
])
def test_bad_calls(call, message):
    with pytest.raises(KindHMLError, match=message):
        checked("", CALLS % call)


@pytest.mark.parametrize("header, message", [
    ("function f()", "either 'public' or 'external'"),
    ("function f() public external", "either 'public' or 'external'"),
    ("function f() public public", "duplicate 'public'"),
    ("constructor() public", "no visibility"),
])
def test_visibility(header, message):
    with pytest.raises(KindHMLError, match=message):
        parse("contract C { " + header + " {} }")


def test_external_function():
    program = checked("", "contract C { function f() external payable {} }")
    assert program.contracts[0].proc("f").payable


@pytest.mark.parametrize("text", [
    "contract var { }",
    "contract C { int default; }",
    "contract C { uint256 x; }",                    # a type of Solidity, not of KindHML
    "contract C { int x; function receive() public payable {} }",
    "contract C { function f(int uint8) public {} }",
    "contract C { function f(int bytes32) public {} }",
])
def test_solidity_reserved_words(text):
    with pytest.raises(KindHMLError, match="reserved word of Solidity|syntax error"):
        parse(text)


def test_address_literals_in_contracts():
    """`address(0)` is null and `address(this)` the contract, as in Solidity."""
    body = body_of("contract C { address a; function f() public {"
                   " require(a != address(0) && a != address(this));"
                   " require(address(this).balance > 0); } }")
    first, second = body.stmts
    assert first.cond.left.right == S.NullLit()
    assert first.cond.right.right == S.ContractAddr("C")
    assert second.cond.left == S.Index(S.Balance(), S.ContractAddr("C"))


def test_address_zero_in_properties():
    """In properties, `address(0)` is a synonym of `null`."""
    assert formula("funds[address(0)] == funds[null]") == "(funds[null] == funds[null])"


@pytest.mark.parametrize("expr, message", [
    ("null", r"address\(0\)"),
    ("this", r"address\(this\)"),
    ("sender", "msg.sender"),
    ("value == 0", "msg.value"),
    ("balance > 0", r"address\(this\).balance"),
    ("balance[a] > 0", r"address\(this\).balance"),
    ("address(a)", r"only address\(0\) and address\(this\)"),
    ("address(5)", r"only address\(0\) and address\(this\)"),
])
def test_contract_code_uses_solidity_names(expr, message):
    text = "contract C { address a; bool b; function f() public { require(%s); } }"
    with pytest.raises(KindHMLError, match=message):
        checked("", text % (expr if "==" in expr or ">" in expr else f"{expr} == a"))


@pytest.mark.parametrize("expr, message", [
    ("b and b", "write '&&'"),
    ("b or b", r"write '\|\|'"),
    ("b -> b", "only occur in properties"),
    ("b implies b", "only occur in properties"),
    ("is_EOA(a)", "only occur in properties"),
    ("sum(m) > 0", "only occur in properties"),
    ("forall x : int . x > 0", "only occur in properties"),
])
def test_property_operators_rejected_in_contracts(expr, message):
    text = ("contract C { address a; bool b; mapping (address => int) m;"
            " function f() public { require(%s); } }")
    with pytest.raises(KindHMLError, match=message):
        checked("", text % expr)
