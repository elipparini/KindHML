"""The solver adapter of Kind 2 (`adapter.py`) and the file-based backends (`backends.py`)."""

import csv
import io
import os
import sys
import time
import types

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                                "src"))
from kindhml import adapter as A  # noqa: E402
from kindhml import backends as B  # noqa: E402
from kindhml import kind2  # noqa: E402


# ------------------------------------------------------------------ backends, no solver

def test_models_of_the_solvers_outputs():
    n2l2 = ";; model-start\n(define-fun x () Int 2)\n(define-fun b () Bool true)\n;; model-end\nsat\n"
    assert B.answer_of(n2l2) == "sat"
    yq = "sat((define-fun x () Int (- 3)) (define-fun trig1 () Bool true))"
    assert B.answer_of(yq) == "sat"
    assert B.model_of(yq) == {"x": "(- 3)", "trig1": "true"}
    z3 = "sat\n(\n  (define-fun y () Real\n    (/ 1.0 2.0))\n  (define-fun f ((a Int)) Int a)\n)\n"
    assert B.model_of(z3) == {"y": "(/ 1.0 2.0)"}         # functions with arguments left out
    assert B.answer_of("unsupported\nunsat\n") == "unsat"


def test_z3_nlqsat_uses_the_tactic_of_the_direct_path():
    from kindhml import direct
    assert B.NLQSAT == direct.TACTIC
    text = B.script("z3-nlqsat", "NRA", ["(declare-fun r () Real)", "(assert (> r 1.0))"], True)
    assert f"(check-sat-using {direct.TACTIC})\n(get-model)" in text
    r = B.solve("z3-nlqsat", "NRA", ["(declare-fun r () Real)",
                                     "(assert (exists ((s Real)) (= (* s s) r)))",
                                     "(assert (> r 1.0))"], 10)
    assert r.answer == "sat"


def test_yicesqs_gets_its_existentials_as_constants():
    body = ["(declare-fun a () Int)",
            "(assert (exists ((y Int)) (and (> y a) (< y 5))))",
            "(assert (! (not (forall ((z Int)) (or (<= z a) (>= z 5)))) :named t1))",
            "(assert (forall ((x Int)) (exists ((y Int)) (> y (+ x a)))))",
            "(assert (or (exists ((y Int)) (= y a)) (=> (forall ((w Int)) (> w a)) false)))"]
    out = B.for_yicesqs(body)
    text = "\n".join(out)
    assert ":named" not in text and "!" not in text.replace("sk!", "")
    # the outer existentials (also the negated universals, and in or / premises of =>) are
    # constants; the existential under a universal stays
    assert text.count("(declare-fun sk!") == 4
    assert "(assert (and (> sk!1 a) (< sk!1 5)))" in out
    assert "(assert (not (or (<= sk!2 a) (>= sk!2 5))))" in out
    assert "(assert (forall ((x Int)) (exists ((y Int)) (> y (+ x a)))))" in out
    assert any(x.startswith("(assert (or (= sk!3 a) (=> (> sk!4 a) false)))") for x in out)


def test_a_quantified_boolean_equality_becomes_two_implications():
    body = ["(declare-fun b () Bool)", "(declare-fun a () Int)",
            "(assert (= b (=> (> a 0) (exists ((y Int)) (> y a)))))",
            "(assert (= a (ite b 1 2)))"]
    assert B.for_yicesqs(body)[2:] == body[2:]           # only on request (a fallback)
    out = B.for_yicesqs(body, expand=True)
    # the positive occurrence is a constant, the negative one a quantifier; equalities
    # without quantifiers stay
    assert out[2] == "(declare-fun sk!1 () Int)"
    assert out[3] == ("(assert (and (=> b (=> (> a 0) (> sk!1 a))) "
                      "(=> (=> (> a 0) (exists ((y Int)) (> y a))) b)))")
    assert out[4] == "(assert (= a (ite b 1 2)))"


def test_yicesqs_gets_the_model_in_a_second_run(monkeypatch):
    """yicesQS crashes on get-model after unsat: the answer first, the model only after sat."""
    scripts = []
    monkeypatch.setattr(B, "find", lambda name: "/bin/yicesqs")

    def run(cmd, timeout):
        text = open(cmd[-1]).read()
        scripts.append(text)
        if "(> x 9)" in text:
            return "unsat\n", "", False, 0, 0
        if "(get-model)" in text and "(= b (exists" in text:
            return "", "", False, None, 0          # crash: no output
        if "(get-model)" in text:
            return "sat((define-fun x () Int 3))", "", False, 0, 0
        return "sat\n", "", False, 0, 0

    r = B.solve("yicesqs", "NIA", ["(declare-fun x () Int)", "(assert (> x 9))"], 10, run=run)
    assert r.answer == "unsat" and len(scripts) == 1 and "(get-model)" not in scripts[0]
    r = B.solve("yicesqs", "NIA", ["(declare-fun x () Int)", "(assert (> x 2))"], 10, run=run)
    assert (r.answer, r.model) == ("sat", {"x": "3"}) and len(scripts) == 3
    # no model with the equality: a third run with it expanded
    q = ["(declare-fun x () Int)", "(declare-fun b () Bool)",
         "(assert (= b (exists ((y Int)) (> y x))))"]
    r = B.solve("yicesqs", "NIA", q, 10, run=run)
    assert (r.answer, r.model) == ("sat", {"x": "3"}) and len(scripts) == 6
    assert "(=> b (> sk!1 x))" in scripts[-1]


def test_renaming_respects_rebinding():
    [e] = B.parse_all("(and (> y 0) (forall ((y Int)) (> y 1)) (let ((y 2)) y) (let ((z y)) z))")
    assert B.show(B._rename(e, "y", "k")) == \
        "(and (> k 0) (forall ((y Int)) (> y 1)) (let ((y 2)) y) (let ((z k)) z))"


def test_chains():
    assert A.parse_chain("z3@1+n2l2-p") == [(("z3",), 1.0), (("n2l2-p",), None)]
    assert A.parse_chain("z3|n2l2+cvc5") == [(("z3", "n2l2"), None), (("cvc5",), None)]
    with pytest.raises(ValueError):
        A.parse_chain("z4")
    with pytest.raises(ValueError):
        A.parse_chain("z3|yicesqs")
    assert kind2.adapter_chain("n2l2") == "n2l2-p"
    assert kind2.adapter_chain("adapter:z3@1+yicesqs") == "z3@1+yicesqs"
    assert kind2.adapter_chain("cvc5") is None
    assert kind2.solver_args("yicesqs") == ["--smt_solver", "z3", "--z3_bin", kind2.ADAPTER]
    env = kind2.solver_env("n2l2")
    assert env["KINDHML_ADAPTER_CHAIN"] == "n2l2-p" and os.access(kind2.ADAPTER, os.X_OK)


def test_the_reader_splits_commands_across_chunks():
    r, w = os.pipe()
    text = b'(set-option :print-success true)\n; a comment (\n(assert (= |a)b| 1)) (echo "x)")'
    os.write(w, text)
    os.close(w)
    with os.fdopen(r, "rb") as f:
        got = list(A.commands_of(f))
    assert got == ["(set-option :print-success true)", "(assert (= |a)b| 1))", '(echo "x)")']


# ------------------------------------------------------------------ a session, fake backend

def session(adapter, commands):
    adapter.out = io.StringIO()
    for c in commands:
        if not adapter.handle(c):
            break
    return adapter.out.getvalue().split("\n")[:-1]


def test_a_kind2_session_with_a_scripted_backend(monkeypatch):
    calls = []

    def fake(name, logic, body, timeout, model=True, run=None):
        calls.append((name, logic, list(body)))
        if any("(> x 10)" in b for b in body):
            return B.Result("unsat", wall=0.01)
        return B.Result("sat", {"x": "7", "%actlit": "true"}, 0.01)

    monkeypatch.setattr(B, "solve", fake)
    monkeypatch.setattr(B, "check_model", lambda *a, **k: "confirmed")
    ad = A.Adapter("n2l2-p", "z3", None)
    out = session(ad, [
        "(set-option :print-success true)",
        "(set-option :produce-models true)",
        "(set-logic NIA)",
        "(declare-fun x () Int)",
        "(declare-fun act () Bool)",
        "(declare-fun y () Int)",
        "(assert (forall ((z Int)) (>= (* x x) z)))",
        "(assert (=> act (> x 10)))",
        "(check-sat)",
        "(get-value (x y))",
        "(push 1)",
        "(assert (! (> x 3) :named t1))",
        "(check-sat-assuming (act))",
        "(get-unsat-core)",
        "(get-unsat-assumptions)",
        "(pop 1)",
        "(check-sat)",
        "(exit)",
    ])
    assert out == ["success"] * 8 + ["sat", "((x 7) (y 0))", "success", "success", "unsat",
                                     "(t1)", "(act)", "success", "sat", "success"]
    # the guarded assertion is pruned while act is not assumed; the quantified queries go to
    # the chain (n2l2-p)
    assert [c[0] for c in calls] == ["n2l2-p", "n2l2-p", "n2l2-p"]
    assert not any("(> x 10)" in b for b in calls[0][2])
    assert "(assert act)" in calls[1][2] and calls[0][1] == "NIA"


def test_quantifier_free_and_real_queries_avoid_int_only_backends(monkeypatch):
    used = []
    monkeypatch.setattr(B, "solve", lambda name, *a, **k: used.append(name) or
                        B.Result("unsat"))
    ad = A.Adapter("n2l2-p", "z3", None)
    session(ad, ["(declare-fun x () Int)", "(assert (> (* x x) 3))", "(check-sat)",
                 "(declare-fun r () Real)", "(assert (forall ((q Real)) (> (* r q) q)))",
                 "(check-sat)"])
    assert used == ["z3", "z3"]


def test_z3i_pushes_a_scope_after_the_logic():
    """z3i: z3 with (push 1) before the assertions, hence its incremental solver."""
    text = B.script("z3i", "NIA", ["(declare-fun x () Int)", "(assert (> x 1))"], True)
    assert text.splitlines() == ["(set-option :produce-models true)", "(set-logic NIA)",
                                 "(push 1)", "(declare-fun x () Int)", "(assert (> x 1))",
                                 "(check-sat)", "(get-model)"]
    assert "(push 1)" not in B.script("z3", "NIA", ["(assert true)"], True)
    assert A.parse_chain("z3i|n2l2") == [(("z3i", "n2l2"), None)]


def test_backends_read_only_their_features():
    assert B.supports("n2l2-p", {"Q", "N", "I"}) and not B.supports("n2l2-p", {"I", "UF"})
    assert not B.supports("n2l2", {"R"}) and B.supports("yicesqs", {"Q", "R"})
    assert B.supports("z3", {"UF", "A", "R"})


def test_a_wrong_model_does_not_count(monkeypatch):
    seq = iter([B.Result("sat", {"x": "1"}), B.Result("unsat")])
    monkeypatch.setattr(B, "solve", lambda *a, **k: next(seq))
    monkeypatch.setattr(B, "check_model", lambda *a, **k: "wrong")
    ad = A.Adapter("yicesqs+z3", "z3", None)
    out = session(ad, ["(declare-fun x () Int)",
                       "(assert (forall ((q Int)) (> (* x q) q)))", "(check-sat)"])
    assert out == ["unsat"]


def fake_solvers(monkeypatch, tmp_path, scripts):
    """Each backend a shell script (name -> its body), whatever its arguments."""
    paths = {}
    for name, body in scripts.items():
        p = tmp_path / name
        p.write_text("#!/bin/sh\n" + body + "\n")
        p.chmod(0o755)
        paths[name] = str(p)
    monkeypatch.setattr(B, "find", lambda name: paths.get(name))


def test_parallel_backends_give_the_first_answer_and_stop_the_others(monkeypatch, tmp_path):
    fake_solvers(monkeypatch, tmp_path, {"z3": "echo unsat", "n2l2": "sleep 30; echo sat"})
    start = time.time()
    winner, r, ended = B.solve_parallel(["n2l2", "z3"], "NIA", ["(assert true)"], 20)
    assert winner == "z3" and r.answer == "unsat" and time.time() - start < 10
    assert [(n, x.answer, x.note) for n, x in ended] == [("z3", "unsat", ""),
                                                         ("n2l2", "unknown", "stopped")]


def test_parallel_backends_skip_a_refused_model_and_wait_for_the_others(monkeypatch, tmp_path):
    fake_solvers(monkeypatch, tmp_path, {
        "z3": "sleep 1; echo sat; echo '((define-fun x () Int 2))'",
        "n2l2": "echo ';; model-start'; echo '(define-fun x () Int 1)'; echo ';; model-end';"
                " echo sat"})
    winner, r, ended = B.solve_parallel(["z3", "n2l2"], "NIA", ["(assert true)"], 20,
                                        accept=lambda name, r: r.model.get("x") != "1")
    assert winner == "z3" and r.answer == "sat" and r.model == {"x": "2"}
    assert [(n, x.answer) for n, x in ended] == [("n2l2", "sat"), ("z3", "sat")]
    winner, r, ended = B.solve_parallel(["z3", "n2l2"], "NIA", ["(assert true)"], 3,
                                        accept=lambda name, r: False)
    assert winner == "" and r.answer == "unknown" and len(ended) == 2


def test_the_later_backends_of_a_parallel_step_can_be_nice(monkeypatch, tmp_path):
    fake_solvers(monkeypatch, tmp_path, {"z3": f"nice > {tmp_path}/z3.nice; sleep 2; echo unknown",
                                         "n2l2": f"nice > {tmp_path}/n2l2.nice; sleep 0.5;"
                                                 " echo unsat"})
    monkeypatch.setattr(B, "NICE", 19)
    winner, r, _ = B.solve_parallel(["z3", "n2l2"], "NIA", ["(assert true)"], 20)
    base = os.nice(0)
    assert winner == "n2l2" and r.answer == "unsat"
    assert int((tmp_path / "z3.nice").read_text()) == base
    assert int((tmp_path / "n2l2.nice").read_text()) == min(19, base + 19)


def test_a_parallel_step_in_a_session(monkeypatch, tmp_path):
    """z3 answers at once unless the query has a product of two constants; n2l2 then gives a
    model, which is trusted (not checked by z3); its negative value is read as (- 2)."""
    fake_solvers(monkeypatch, tmp_path, {
        "z3": "if grep -q '(\\* x y)' \"$2\"; then sleep 30; echo unknown; else echo unsat; fi",
        "n2l2": "sleep 1; echo ';; model-start'; echo '(define-fun x () Int 3)';"
                " echo '(define-fun y () Int -2)'; echo ';; model-end'; echo sat"})
    checked = []
    monkeypatch.setattr(B, "check_model", lambda logic, body, model, t: checked.append(model)
                        or "confirmed")
    ad = A.Adapter("z3|n2l2", "z3", None)
    out = session(ad, ["(declare-fun x () Int)", "(declare-fun y () Int)",
                       "(assert (forall ((q Int)) (> (* x q) q)))", "(check-sat)",
                       "(assert (forall ((q Int)) (> (* x y) q)))", "(check-sat)",
                       "(get-value (x y))"])
    assert out == ["unsat", "sat", "((x 3) (y (- 2)))"] and checked == []


def test_models_must_give_literals_to_the_constants_of_the_assertions():
    body = ["(declare-fun x () Int)", "(declare-fun y () Int)", "(declare-fun b () Bool)",
            "(declare-fun r () Real)", "(assert (or b (> (* x r) 1.0)))"]
    assert B.literal_model(body, {"x": "-3", "b": "true", "r": "(- (/ 1 3))"}) == \
        {"x": "(- 3)", "b": "true", "r": "(- (/ 1 3))"}       # y: in no assertion
    assert B.literal_model(body, {"x": "(- 3)", "b": "false", "r": "0.5"}) is not None
    assert B.literal_model(body, {"x": "1", "r": "2.0"}) is None              # b is missing
    assert B.literal_model(body, {"x": "1", "r": "2.0",
                                  "b": "(let ((a!1 (> x 0))) a!1)"}) is None  # not a literal
    assert B.literal_model(body, {"x": "1.5", "b": "true", "r": "1"}) is None # x: no integer


def test_large_kind2_inputs_go_to_kind2s_own_solvers(monkeypatch):
    from kindhml import verify as V
    small, large = "x" * 1000, "x" * 3000
    monkeypatch.setattr(V, "ADAPTER_MAX_MB", 0.002)
    assert V._solvers_for(small, ("adapter:z3i|n2l2",)) == ("adapter:z3i|n2l2",)
    assert V._solvers_for(large, ("adapter:z3i|n2l2",)) == ("z3", "cvc5")
    assert V._solvers_for(large, ("cvc5-mbqi", "adapter:z3i|n2l2")) == ("cvc5-mbqi", "z3")
    assert V._solvers_for(large, ("adapter:z3", "z3", "cvc5")) == ("z3", "cvc5")
    assert V._solvers_for(large, ("z3", "cvc5")) == ("z3", "cvc5")
    monkeypatch.setattr(V, "ADAPTER_MAX_MB", 0.0)              # no limit
    assert V._solvers_for(large, ("adapter:z3i|n2l2",)) == ("adapter:z3i|n2l2",)


def test_a_trusted_model_is_not_checked_but_a_malformed_one_does_not_count(monkeypatch):
    """n2l2's model goes to Kind 2 without z3's check; a model with a formula as a value is
    skipped, and the chain goes on (here to z3)."""
    query = ["(declare-fun x () Int)", "(declare-fun b () Bool)",
             "(assert (and b (forall ((q Int)) (> (* x q) q))))", "(check-sat)",
             "(get-value (x b))"]
    monkeypatch.setattr(B, "check_model", lambda *a, **k: pytest.fail("z3 checked n2l2"))
    monkeypatch.setattr(B, "solve", lambda *a, **k: B.Result("sat", {"x": "4", "b": "true"}))
    assert session(A.Adapter("n2l2", "z3", None), query) == ["sat", "((x 4) (b true))"]
    seq = iter([B.Result("sat", {"x": "4", "b": "(forall ((q Int)) (> q x))"}),
                B.Result("sat", {"x": "5", "b": "true"})])
    used = []
    monkeypatch.setattr(B, "solve", lambda name, *a, **k: used.append(name) or next(seq))
    assert session(A.Adapter("n2l2-p+z3", "z3", None), query) == ["sat", "((x 5) (b true))"]
    assert used == ["n2l2-p", "z3"]


def test_the_events_show_the_time_outside_the_checks(monkeypatch, tmp_path):
    """With every duration above the threshold: a check-begin for the check, a wait before
    each command, and a slow row for each answered command other than the check."""
    monkeypatch.setattr(B, "solve", lambda *a, **k: B.Result("unsat", wall=0.01))
    monkeypatch.setattr(A, "SLOW_SECONDS", -1.0)
    monkeypatch.setenv("KINDHML_CALL_LOG", str(tmp_path))
    for var in ("KINDHML_ADAPTER_DEADLINE", "KINDHML_ADAPTER_CHAIN", "KINDHML_ADAPTER_QF"):
        monkeypatch.delenv(var, raising=False)
    r, w = os.pipe()
    os.write(w, b"(declare-fun x () Int)\n(assert (> (* x x) 3))\n(check-sat)\n(exit)\n")
    os.close(w)
    with os.fdopen(r, "rb") as f:
        monkeypatch.setattr(sys, "stdin", types.SimpleNamespace(buffer=f))
        assert A.main([]) == 0
    with open(tmp_path / "adapter-events.csv") as f:
        events = [(e["event"], e["head"]) for e in csv.DictReader(f)]
    assert ("check-begin", "check-sat") in events
    assert [h for e, h in events if e == "wait"] == ["declare-fun", "assert", "check-sat", "exit"]
    assert [h for e, h in events if e == "slow"] == ["declare-fun", "assert"]
    with open(tmp_path / "adapter.csv") as f:
        assert [row["trace"] for row in csv.DictReader(f)] == ["z3:unsat:0.01"]


def test_undecided_or_slow_checks_are_kept_for_a_replay(monkeypatch, tmp_path):
    """Check 1 is decided at once: not saved, but its commands are in the session. Check 2 is
    unknown at once: saved at its end. Check 3 is slow: saved while it runs ("in-flight"),
    then its answer."""
    seq = iter([(0.0, "unsat"), (0.0, "unknown"), (0.5, "sat")])

    def solve(*a, **k):
        wait, answer = next(seq)
        time.sleep(wait)
        return B.Result(answer, wall=wait)

    monkeypatch.setattr(B, "solve", solve)
    monkeypatch.setattr(A, "KEEP_SECONDS", 0.1)
    ad = A.Adapter("z3", "z3", None, keep_dir=str(tmp_path))
    out = session(ad, ["(declare-fun x () Int)", "(assert (> (* x x) 3))", "(check-sat)",
                       "(assert (< x 2))", "(check-sat)", "(check-sat)", "(exit)"])
    assert out == ["unsat", "unknown", "sat"]
    with open(tmp_path / "keep.csv") as f:
        rows = list(csv.DictReader(f))
    assert [(r["check"], r["answer"]) for r in rows] == [("2", "unknown"), ("3", "in-flight"),
                                                         ("3", "sat")]
    query = (tmp_path / rows[0]["query"]).read_text()
    assert "(assert (< x 2))" in query and query.rstrip().endswith("(check-sat)")
    lines = (tmp_path / rows[0]["session"]).read_text().splitlines()
    assert lines == ["(declare-fun x () Int)", "(assert (> (* x x) 3))", "(check-sat)",
                     "; check 1", "(assert (< x 2))", "(check-sat)", "; check 2",
                     "(check-sat)", "; check 3"]


# ------------------------------------------------------------------ real backends (server)

needs = {name: pytest.mark.skipif(B.find(name) is None, reason=f"{name} not available")
         for name in ("z3", "n2l2-p", "yicesqs")}
QUERY = ["(declare-fun a () Int)", "(declare-fun b () Bool)",
         "(assert (and b (exists ((y Int)) (and (> (* y y) a) (< y 5) (> a 3)))))"]


@pytest.mark.parametrize("name", ["z3", "z3i", "n2l2-p", "yicesqs"])
def test_each_backend_answers_with_a_checked_model(name):
    if B.find(name) is None:
        pytest.skip(f"{name} not available")
    r = B.solve(name, "NIA", QUERY, 30)
    assert r.answer == "sat", r
    assert int(r.model["a"].replace("(- ", "-").rstrip(")")) > 3
    assert B.check_model("NIA", QUERY, r.model) == "confirmed"
    r = B.solve(name, "NIA", QUERY + ["(assert (forall ((z Int)) (> (* z z) a)))",
                                      "(assert (>= a 0))"], 30)
    assert r.answer == "unsat", r


def test_kind2_through_the_adapter(monkeypatch, tmp_path):
    """Kind 2 with n2l2 for every query (also the quantifier-free ones): a proof, and a
    counterexample built from n2l2's model (get-value)."""
    if B.find("n2l2-p") is None:
        pytest.skip("n2l2 not available")
    try:
        kind2.find_kind2()
    except FileNotFoundError:
        pytest.skip("Kind 2 not available")
    monkeypatch.setenv("KINDHML_ADAPTER_QF", "n2l2-p")
    monkeypatch.setenv("KINDHML_CALL_LOG", str(tmp_path))
    # (n2l2 does not prove x * x + y * y >= 2 * x * y, which z3 proves at once: 2026-11-18)
    lus = ("node top (x: int; y: int) returns (ok, bad: bool);\nlet\n"
           "  ok = x * x >= 0;\n  bad = x * y <> 6;\n"
           "  --%PROPERTY \"ok\" ok;\n  --%PROPERTY \"bad\" bad;\ntel\n")
    out = kind2.run(lus, 60, solver="n2l2", extra_args=["--enable", "BMC", "--enable", "IND"],
                    cex=True)
    status = {p.name: p for p in out.properties}
    assert status["ok"].status == "valid", out.raw[-2000:]
    assert status["bad"].status == "invalid", out.raw[-2000:]
    streams = {s["name"]: dict((int(k), v) for k, v in s.get("instantValues", []))
               for block in status["bad"].counterexample if block.get("name") == "top"
               for s in block.get("streams", [])}
    assert int(streams["x"][0]) * int(streams["y"][0]) == 6
    with open(tmp_path / "adapter.csv") as f:
        log = f.read()
    assert "n2l2-p:sat" in log and "n2l2-p:unsat" in log


# ------------------------------------------------------------------ option B: the z3 session

CUBES = ["(declare-fun x () Int)", "(declare-fun y () Int)",
         "(assert (and (> x 1) (> y 1)))"]
# no cube is a sum of two positive cubes (Fermat, n = 3): unsat, which z3 does not decide
HARD = ["(declare-fun z () Int)",
        "(assert (and (> z 1) (= (+ (* x x x) (* y y y)) (* z z z))))"]


@needs["z3"]
def test_the_session_answers_and_gives_its_values_and_cores():
    ad = A.Adapter("kind2z3", "kind2z3", None)
    out = session(ad, ["(set-option :print-success true)",
                       "(set-option :produce-unsat-assumptions true)"] + CUBES + [
        "(declare-fun a () Bool)", "(assert (=> a (< x 0)))",
        "(check-sat-assuming ((not a)))", "(get-value ((> x 1)))",
        "(check-sat-assuming (a))", "(get-unsat-assumptions)", "(exit)"])
    assert out == ["success"] * 7 + ["sat", "(((> x 1) true))", "unsat", "(a)", "success"]
    assert ad.session.restarts == 0


@needs["z3"]
def test_the_session_gets_the_commands_without_waiting_and_logs_its_errors(tmp_path):
    """The commands are posted to z3 (more than `POST_MAX`, so that some answers are read
    while posting); their answers are read before the check, and an error of z3 is logged;
    Kind 2 gets the same answers."""
    ad = A.Adapter("kind2z3", "kind2z3", None, log_dir=str(tmp_path))
    many = [f"(declare-const c{i} Int)" for i in range(2 * A.POST_MAX + 5)]
    out = session(ad, ["(set-option :print-success true)"] + CUBES + many + [
        "(assert (> w 0))", "(check-sat)", "(get-value ((> x 1)))"])
    assert out == ["success"] * (5 + len(many)) + ["sat", "(((> x 1) true))"]
    with open(tmp_path / "adapter-events.csv") as f:
        events = list(csv.DictReader(f))
    assert [e["head"] for e in events if e["event"] == "z3-error"] == ["assert"]
    assert not ad.session.waiting and ad.session.restarts == 0


def pigeons(n):
    """n+1 pigeons in n holes: unsat, and hard for z3."""
    out = [f"(declare-const p{i}_{j} Bool)" for i in range(n + 1) for j in range(n)]
    out += ["(assert (or " + " ".join(f"p{i}_{j}" for j in range(n)) + "))"
            for i in range(n + 1)]
    out += [f"(assert (or (not p{i}_{j}) (not p{k}_{j})))" for j in range(n)
            for i in range(n + 1) for k in range(i + 1, n + 1)]
    return out


@needs["z3"]
def test_the_session_ends_at_its_memory_limit_and_starts_again():
    """z3 with a memory limit of its own ends when a check reaches it (its error goes to
    stderr); the next command starts it again with its state."""
    s = A.Z3Session([], memory_mb=20)
    try:
        s.post("(push 1)")
        for text in pigeons(11):
            s.post(text)
        s.check("(check-sat)")
        assert s.read(60.0) in ("", '(error "out of memory")')
        assert s.restarts == 0 and not s.alive()
        assert s.send("(pop 1)") == "success"
        assert s.restarts == 1
        s.post("(declare-const x Int)")
        s.post("(assert (> x 2))")
        s.check("(check-sat)")
        assert s.read(30.0) == "sat"
        assert s.restarts == 1 and not s.errors
    finally:
        s.close()


@needs["z3"]
def test_the_session_starts_again_with_its_state_if_z3_ended():
    """z3 ended while idle (as after a SIGINT that came when its check had ended): the next
    command or check starts it again with the commands that changed its state."""
    s = A.Z3Session([])
    try:
        for text in ["(declare-const x Int)", "(assert (> x 1))"]:
            assert s.send(text) == "success"
        s.proc.kill()
        s.proc.wait()
        assert s.send("(assert (< x 3))") == "success"
        assert s.restarts == 1
        s.proc.kill()
        s.proc.wait()
        s.check("(check-sat)")
        assert s.read(30.0) == "sat"
        assert s.restarts == 2
        assert s.send("(get-value (x))") == "((x 2))"
    finally:
        s.close()


@needs["z3"]
def test_the_session_is_interrupted_when_n2l2_answers_first(monkeypatch, tmp_path):
    """n2l2 (a script) answers the hard check while z3 searches: z3 is interrupted, keeps its
    state, and answers the next checks (z3 decides them before the script answers)."""
    p = tmp_path / "n2l2"
    p.write_text("#!/bin/sh\nsleep 1; echo unsat\n")
    p.chmod(0o755)
    real = B.find
    monkeypatch.setattr(B, "find", lambda name: str(p) if name == "n2l2" else real(name))
    ad = A.Adapter("kind2z3|n2l2", "kind2z3|n2l2", None)
    start = time.time()
    out = session(ad, ["(set-option :print-success true)"] + CUBES + ["(push 1)"] + HARD + [
        "(check-sat)", "(pop 1)", "(check-sat-assuming ((< x 0)))", "(check-sat)",
        "(get-value ((> y 1)))"])
    assert out == ["success"] * 7 + ["unsat", "success", "unsat", "sat", "(((> y 1) true))"]
    assert ad.session.restarts == 0
    assert time.time() - start < 20


@needs["z3"]
def test_kind2_through_the_session(monkeypatch, tmp_path):
    """Kind 2 drives the z3 session (with n2l2 in parallel on quantified checks): a proof,
    a counterexample whose values come from z3 (get-value forwarded)."""
    try:
        kind2.find_kind2()
    except FileNotFoundError:
        pytest.skip("Kind 2 not available")
    monkeypatch.setenv("KINDHML_ADAPTER_QF", "kind2z3")
    monkeypatch.setenv("KINDHML_CALL_LOG", str(tmp_path))
    lus = ("node top (x: int; y: int) returns (ok, bad: bool);\nlet\n"
           "  ok = x * x + y * y >= 2 * x * y;\n  bad = x * y <> 6;\n"
           "  --%PROPERTY \"ok\" ok;\n  --%PROPERTY \"bad\" bad;\ntel\n")
    out = kind2.run(lus, 60, solver="adapter:kind2z3|n2l2",
                    extra_args=["--enable", "BMC", "--enable", "IND"], cex=True)
    status = {p.name: p for p in out.properties}
    assert status["ok"].status == "valid", out.raw[-2000:]
    assert status["bad"].status == "invalid", out.raw[-2000:]
    streams = {s["name"]: dict((int(k), v) for k, v in s.get("instantValues", []))
               for block in status["bad"].counterexample if block.get("name") == "top"
               for s in block.get("streams", [])}
    assert int(streams["x"][0]) * int(streams["y"][0]) == 6
    with open(tmp_path / "adapter.csv") as f:
        log = f.read()
    assert "kind2z3:sat" in log and "kind2z3:unsat" in log
