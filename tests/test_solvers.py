"""The solvers of a run (`solvers.py`): the strategy of each list, the overrides of the
environment, the options, detection, the program's arithmetic (`verify.uses_reals`), and a
solver defined by its command line as a backend of the adapter (with z3: marker kind2)."""

import glob
import json
import os
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                                "src"))
from kindhml import adapter as A  # noqa: E402
from kindhml import backends as B  # noqa: E402
from kindhml import kind2  # noqa: E402
from kindhml import solvers  # noqa: E402
from kindhml import verify as V  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
St = solvers.Strategy
# the best configuration measured on the integer families (2026-11-21, run bc26)
BC26 = St(("cvc5", "z3"), ("adapter:kind2z3|cvc5-mbqi",),
          ("cvc5-mbqi", "adapter:kind2z3|cvc5-mbqi"), ("z3", "cvc5"), "kind2z3")
# the lists before the option
BEFORE = St(("cvc5", "z3"), ("z3", "cvc5"), ("cvc5-mbqi", "z3"), ("z3", "cvc5"), "kind2z3")


@pytest.fixture
def run_config(monkeypatch):
    """Sets the solvers of the run without looking for them; restores the configuration."""
    saved = solvers.CONFIG
    monkeypatch.setenv(solvers.COMMANDS_VAR, "{}")
    for var in ("KINDHML_AUTO_ORDER", "KINDHML_FREE_SOLVERS", "KINDHML_INT_WITNESS_SOLVERS",
                "KINDHML_HOUDINI_SOLVERS", "KINDHML_ADAPTER_QF"):
        monkeypatch.delenv(var, raising=False)

    def use(*names):
        solvers.CONFIG = solvers.Config(tuple(names), False)
        solvers._CACHE.clear()
    yield use
    solvers.CONFIG = saved
    solvers._CACHE.clear()


@pytest.mark.parametrize("listed, reals, expected", [
    (["z3", "cvc5"], False, BC26),
    (["z3", "cvc5", "n2l2", "yicesqs"], False, BC26),
    (["z3", "cvc5"], True, BEFORE),
    (["cvc5", "z3", "n2l2", "yicesqs"], True, BEFORE),
    (["z3"], False, St(("z3",), ("z3",), ("z3",), ("z3",), "kind2z3")),
    (["cvc5"], False, St(("cvc5",), ("cvc5",), ("cvc5-mbqi",), ("cvc5",), "cvc5-mbqi")),
    (["z3", "n2l2"], False, St(("z3",), ("adapter:kind2z3|n2l2",), ("adapter:kind2z3|n2l2",),
                               ("z3",), "kind2z3")),
    (["z3", "n2l2"], True, St(("z3",), ("z3",), ("z3",), ("z3",), "kind2z3")),
    (["n2l2"], True, St(("z3",), ("z3",), ("z3",), ("z3",), "z3")),     # the tool's own z3
    (["z3", "yicesqs"], False, St(("z3",), ("adapter:kind2z3+yicesqs",),
                                  ("adapter:kind2z3+yicesqs",), ("z3",), "kind2z3")),
    (["yicesqs"], True, St(*[("adapter:yicesqs",)] * 4, "yicesqs")),
    (["z3", "cvc5", "foo"], False,
     St(("cvc5", "z3"), ("adapter:kind2z3|cvc5-mbqi|foo",),
        ("cvc5-mbqi", "adapter:kind2z3|cvc5-mbqi|foo"), ("z3", "cvc5"), "kind2z3")),
    (["foo", "bar"], False, St(*[("adapter:foo|bar",)] * 4, "foo|bar")),
    (["z3", "foo"], True, St(("z3",), ("z3", "adapter:foo"), ("z3", "adapter:foo"), ("z3",),
                             "kind2z3")),
])
def test_the_strategy_of_each_list(listed, reals, expected):
    assert solvers.plan(listed, reals) == expected


def test_each_variable_overrides_its_role(run_config, monkeypatch):
    run_config("z3", "cvc5")
    assert solvers.strategy(False) == BC26 and solvers.strategy(True) == BEFORE
    monkeypatch.setenv("KINDHML_FREE_SOLVERS", "z3")       # Houdini follows, as before
    monkeypatch.setenv("KINDHML_ADAPTER_QF", "kind2z3|z3")
    run_config("z3", "cvc5")
    assert solvers.strategy(False) == St(("cvc5", "z3"), ("z3",),
                                         ("cvc5-mbqi", "adapter:kind2z3|cvc5-mbqi"), ("z3",),
                                         "kind2z3|z3")
    monkeypatch.setenv("KINDHML_HOUDINI_SOLVERS", "cvc5")
    monkeypatch.setenv("KINDHML_AUTO_ORDER", "z3")
    monkeypatch.setenv("KINDHML_INT_WITNESS_SOLVERS", "adapter:n2l2")
    run_config("z3", "cvc5")
    assert solvers.strategy(False) == St(("z3",), ("z3",), ("adapter:n2l2",), ("cvc5",),
                                         "kind2z3|z3")


def test_options():
    assert solvers.parse_list("Z3, cvc5,z3") == ["z3", "cvc5"]
    with pytest.raises(ValueError):
        solvers.parse_list("z3,,cvc5")
    assert solvers.parse_command("foo=foo --t={seconds} {file}") == (
        "foo", ["foo", "--t={seconds}", "{file}"])
    for bad in ("foo", "1x=x {file}", "z3x=z3 {file}", "cvc5-mine=c {file}", "kind2z3=k {file}",
                "foo=foo -q"):
        with pytest.raises(ValueError):
            solvers.parse_command(bad)
    assert solvers.expand(["foo", "--t={seconds}", "{file}", "--ms={ms}"], "/q.smt2", 2.5) == [
        "foo", "--t=3", "/q.smt2", "--ms=2500"]
    assert solvers.expand(["foo", "{seconds}", "{file}"], "/q", 0.2)[1] == "1"


def fake(tmp_path, name, body="echo unknown"):
    p = tmp_path / name
    p.write_text("#!/bin/sh\n" + body + "\n")
    p.chmod(0o755)
    return str(p)


def test_detection_and_errors(run_config, monkeypatch, tmp_path):
    empty = tmp_path / "bin"
    empty.mkdir()
    monkeypatch.setenv("PATH", str(empty))
    monkeypatch.setenv("Z3", fake(tmp_path, "z3"))
    monkeypatch.setenv("CVC5", fake(tmp_path, "cvc5"))
    monkeypatch.delenv("N2L2", raising=False)
    monkeypatch.delenv("YICESQS", raising=False)
    assert solvers.detect() == ["z3", "cvc5"]
    c = solvers.configure()
    assert c.listed == ("z3", "cvc5") and c.detected
    fake(empty, "n2l-rs")                       # n2l2 on the PATH under its binary's name
    assert solvers.detect() == ["z3", "cvc5", "n2l2"]
    c = solvers.configure(["cvc5"], [f"mine={fake(tmp_path, 'mine')} {{file}}"])
    assert c.listed == ("cvc5", "mine") and not c.detected
    assert json.loads(os.environ[solvers.COMMANDS_VAR])["mine"][1] == "{file}"
    assert kind2.adapter_chain("mine") == "mine"
    assert kind2.solver_args("mine") == ["--smt_solver", "z3", "--z3_bin", kind2.ADAPTER]
    assert B.known("mine") and B.raceable("mine") and not B.known("other")
    assert A.parse_chain("kind2z3|cvc5-mbqi|mine") == [(("kind2z3", "cvc5-mbqi", "mine"), None)]
    with pytest.raises(ValueError):
        solvers.configure(["z3", "other"])          # unknown, without a command
    with pytest.raises(ValueError):
        solvers.configure(["yicesqs"])              # not installed
    with pytest.raises(ValueError):
        solvers.configure(["z3"], ["gone=/no/such/solver {file}"])


@pytest.mark.parametrize("path", sorted(glob.glob(os.path.join(ROOT, "contracts", "*", "*.sol"))))
def test_real_arithmetic_of_each_contract(path):
    family = os.path.basename(os.path.dirname(path))
    if family == "regression":
        pytest.skip("not a family")
    assert V.uses_reals(V.load(path)[0]) == ("real" in family)


def test_real_fields_without_real_balances():
    program = V.load(os.path.join(ROOT, "tests", "contracts", "reals.sol"))[0]
    assert program.balance_type != V.S.REAL and V.uses_reals(program)


@pytest.mark.kind2
def test_a_defined_solver_answers_races_and_serves_a_session(run_config, monkeypatch, tmp_path):
    """A solver defined by its command line (here z3 under another name) as a backend: alone,
    in a race with cvc5-mbqi, and in a session of the adapter; a wrong model does not
    count."""
    z3 = solvers.binary("z3")
    if z3 is None:
        pytest.skip("z3 not available")
    liar = fake(tmp_path, "liar", "echo sat; echo '((define-fun x () Int 0))'")
    solvers.configure(["z3"], [f"zz={z3} -T:{{seconds}} {{file}}", f"liar={liar} {{file}}"])
    query = ["(declare-fun x () Int)", "(assert (> (* x x) 3))"]
    r = B.solve("zz", "QF_NIA", query, 10)
    assert r.answer == "sat" and B.check_model("QF_NIA", query, r.model) == "confirmed"
    names = ["zz"] + (["cvc5-mbqi"] if B.find("cvc5-mbqi") else [])
    winner, r, _ = B.solve_parallel(names, "QF_NIA", query + ["(assert (< x 0))"], 10)
    assert winner in names and r.answer == "sat"
    out = A.Adapter("zz", "zz", None)
    lines = ["(declare-fun x () Int)", "(assert (> (* x x) 3))", "(check-sat)",
             "(get-value (x))", "(assert (< (* x x) 0))", "(check-sat)"]
    res = [x for x in _session(out, lines) if x != "success"]
    assert res[0] == "sat" and res[2] == "unsat"
    assert _session(A.Adapter("liar", "liar", None), lines[:3]) == ["unknown"]


def _session(adapter, commands):
    import io
    adapter.out = io.StringIO()
    for c in commands:
        if not adapter.handle(c):
            break
    return adapter.out.getvalue().split("\n")[:-1]
