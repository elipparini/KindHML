"""The call log of the solver calls (`calllog.py`, KINDHML_CALL_LOG)."""

import csv
import os
import subprocess
import sys
import time

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                                "src"))
from kindhml import calllog, kind2  # noqa: E402


def rows(d):
    with open(os.path.join(d, "calls.csv")) as f:
        return list(csv.DictReader(f))


def test_off_by_default(tmp_path, monkeypatch):
    monkeypatch.delenv("KINDHML_CALL_LOG", raising=False)
    calllog.record("direct", "z3/nlqsat", time.time(), 1.0, 10, "valid")
    assert not os.listdir(tmp_path)


def test_one_row_per_call_with_the_task(tmp_path, monkeypatch):
    monkeypatch.setenv("KINDHML_CALL_LOG", str(tmp_path))
    calllog.start_task(os.path.join("contracts", "bank", "bank.sol"), "P1")
    calllog.record("direct", "z3/nlqsat", time.time() - 0.5, 2.0, 123, "invalid")
    calllog.record("extend", "z3", time.time(), 0.25, 7, "sat")
    r = rows(tmp_path)
    assert [x["kind"] for x in r] == ["direct", "extend"]
    assert r[0]["task"] == os.path.join("contracts", "bank", "bank.sol") + ":P1"
    assert r[0]["role"] == "direct" and r[0]["answer"] == "invalid"
    assert float(r[0]["wall"]) >= 0.5 and r[0]["budget"] == "2.000" and r[0]["size"] == "123"
    # the caller of `record` is this test
    assert r[1]["stack"].startswith("test_one_row_per_call_with_the_task:")


def test_processes_append_to_one_file_with_one_header(tmp_path):
    code = ("import sys, time; sys.path.insert(0, sys.argv[1]);"
            "from kindhml import calllog;"
            "[calllog.record('extend', 'z3', time.time(), 1.0, i, 'unsat') for i in range(50)]")
    src = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src")
    env = {**os.environ, "KINDHML_CALL_LOG": str(tmp_path)}
    procs = [subprocess.Popen([sys.executable, "-c", code, src], env=env) for _ in range(4)]
    assert all(p.wait() == 0 for p in procs)
    with open(os.path.join(tmp_path, "calls.csv")) as f:
        lines = f.read().splitlines()
    assert lines[0] == ",".join(calllog.FIELDS)
    assert len(lines) == 1 + 200
    assert all(len(next(csv.reader([x]))) == len(calllog.FIELDS) for x in lines[1:])


def test_roles_from_the_callers():
    assert calllog.role("kind2", ["_free_run_cex:1", "attempt:2", "_houdini_pass:3"],
                        "BMC,IND") == "houdini"
    assert calllog.role("kind2", ["kind2_search:1", "_rounds:2"], "") == "kind2-search"
    assert calllog.role("kind2", ["_rounds:1696"], "BMC") == "reach"
    assert calllog.role("kind2", ["_final_state:1", "_rounds:2"], "BMC") == "confirm"
    assert calllog.role("kind2", ["_free_run:1", "_rounds:2"], "BMC,IND") == "free"
    assert calllog.role("kind2", ["_rounds:1572"], "BMC,IND") == "free"
    assert calllog.role("direct", ["_direct_check:1"], "") == "direct"


def test_kind2_answer_counts_statuses():
    out = kind2.Kind2Output([kind2.PropertyResult("a", "valid"),
                             kind2.PropertyResult("b", "unknown"),
                             kind2.PropertyResult("c", "unknown")],
                            errors=["x"], timed_out=True)
    assert calllog.kind2_answer(out) == ("unknown=2,valid=1", "timed_out,errors=1")


def test_a_run_of_kind2_is_logged(tmp_path, monkeypatch):
    try:
        kind2.find_kind2()
    except FileNotFoundError:
        pytest.skip("Kind 2 not available")
    monkeypatch.setenv("KINDHML_CALL_LOG", str(tmp_path))
    lus = ("node top (x: int) returns (ok: bool);\nlet\n  ok = x * x >= 0;\n"
           "  --%PROPERTY ok;\ntel\n")
    out = kind2.run(lus, 20, solver="z3", extra_args=["--enable", "BMC", "--enable", "IND"])
    [r] = rows(tmp_path)
    assert r["kind"] == "kind2" and r["solver"] == "z3" and r["engines"] == "BMC,IND"
    assert r["answer"] == calllog.kind2_answer(out)[0]
    assert r["role"] == "free" and r["size"] == str(len(lus))
