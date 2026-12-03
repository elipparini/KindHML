"""SMT solvers run on one standalone query (an SMT-LIB file): z3, cvc5 with MBQI alone, n2l2
and yicesQS. Used by the solver adapter of Kind 2 (`adapter.py`), which answers each check-sat
of Kind 2 by running them on the query (2026-11-18, the study of the solvers of each role).

* z3 (`kind2.find_z3`) and cvc5 (`kind2.find_cvc5`; the options of Kind 2 and of the solver
  "cvc5-mbqi", without --incremental): every logic.
* "z3i": z3 on the query preceded by `(push 1)`, so that z3 uses its incremental solver (the
  SMT core) as with Kind 2, not the strategy of the logic for one check (2026-11-19: on
  quantified NIA checks of lending_int, the strategy of the logic times out at 60 s where the
  SMT core answers in 0.02 s; 10 MB checks: 37 s against 0.6 s).
* "z3-nlqsat": z3 with the tactic of the direct path (`direct.TACTIC`, `(then simplify
  nlqsat)`), for real arithmetic (2026-11-22, the study of the real families).
* n2l2 ($N2L2, `n2l-rs`): quantified nonlinear integer arithmetic only (it stops with a panic
  on a real number). Option -p ("n2l2-p"): preprocessing by z3's tactics. Its models come
  only with --print-model (`get-model` prints "unsupported").
* yicesQS ($YICESQS, the binary of SMT-COMP 2026, `-auto_portfolio S` with S the time
  limit). It rejects `:named` annotations, and it crashes (segmentation fault, its answer
  lost) when it prints the model of a formula whose quantifiers in positive position are all
  existential (checked on 2026-11-18 on `(exists ((y Int)) (and (> y a) (< y 5)))`; a
  universal one, or an existential under a universal, is fine). So the query is rewritten
  for it (`for_yicesqs`): annotations removed, and the existentials reached from the
  assertions through and, or, not and the conclusion of => (in positive position, or
  universals in negative position) replaced by fresh constants. The rewritten query is
  satisfiable iff the query is (Skolemization), and a model of it gives one of the query.

`solve` returns the answer and, for sat, the values of the nullary constants of the model;
`literal_model` checks its form (Kind 2 reads the values: literals, and one for each constant
of the assertions; n2l2 -p may give a formula, or omit constants it eliminated, 2026-11-20);
`check_model` checks a model with z3: the query with the values asserted is satisfiable
(confirmed), unsatisfiable (the model is wrong), or undecided. The adapter uses
`check_model` only for the backends not in `TRUSTED`.

A solver defined with --solver_command (`solvers.commands`) is a backend too: its command
line is its template, its query has `produce-models`, `check-sat` and `get-model`, it answers
in one run (it can race), it reads every feature, and its models are checked by z3."""

from __future__ import annotations

import os
import re
import selectors
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from math import ceil
from typing import Callable, Dict, List, Optional, Sequence, Tuple

from . import solvers

BACKENDS = ("z3", "z3i", "z3-nlqsat", "cvc5", "cvc5-mbqi", "n2l2", "n2l2-p", "yicesqs",
            "kind2z3")
# "kind2z3": not a file-based backend but the z3 process that the adapter keeps and feeds with
# Kind 2's commands (`adapter.Z3Session`, option B of 2026-11-20); only in the first step of a
# chain, alone or in parallel with file-based backends
Z3S = ("z3", "z3i", "z3-nlqsat", "kind2z3")     # their models need no check
NLQSAT = "(then simplify nlqsat)"               # = direct.TACTIC (test_adapter.py)
# backends whose models are not checked by z3 (`check_model`), only for their form
# (`literal_model`): n2l2 is trusted (decided with the user, 2026-11-20; no n2l2 model was ever
# refuted, and the checks cost up to 5 s each when z3 cannot decide them)
TRUSTED = Z3S + ("n2l2", "n2l2-p")
# the features of a query (`smt_trace.FEATURES`: Q quantifiers, N nonlinear, I and R integer and
# real arithmetic, UF uninterpreted functions, A arrays, BV bit-vectors) that a backend reads;
# the others read every feature. n2l2 stops with a panic on a real number and answers unknown
# at once on an uninterpreted function (a QF_UFNIA query of Kind 2's induction, 2026-11-18).
SUPPORTED = {"n2l2": frozenset("QNI"), "n2l2-p": frozenset("QNI"),
             "yicesqs": frozenset({"Q", "N", "I", "R", "BV"})}


def supports(name: str, features) -> bool:
    """Whether the backend `name` reads a query with these features."""
    return name not in SUPPORTED or set(features) <= SUPPORTED[name]
KIND2_CVC5 = ["--ext-rew-prep=use", "--mbqi", "--full-saturate-quant"]   # CVC5Driver.ml
MBQI_ALONE = ["--no-cegqi", "--no-sygus-inst"]                          # bin/cvc5-mbqi
MODEL_CHECK_SECONDS = 5.0


@dataclass
class Result:
    answer: str                         # sat, unsat, unknown
    model: Dict[str, str] = field(default_factory=dict)   # sat: constant -> value (SMT-LIB)
    wall: float = 0.0
    note: str = ""                      # unknown: why (timeout, crash, error ...)


# ------------------------------------------------------------------ s-expressions

_TOKEN = re.compile(r';[^\n]*|\(|\)|\|[^|]*\||"(?:[^"]|"")*"|[^\s()|";]+')


def parse_all(text: str) -> list:
    """The s-expressions of `text`: a token is a str, a list is a list (comments dropped)."""
    stack: List[list] = [[]]
    for m in _TOKEN.finditer(text):
        tok = m.group()
        if tok[0] == ";":
            continue
        if tok == "(":
            stack.append([])
        elif tok == ")":
            if len(stack) > 1:
                done = stack.pop()
                stack[-1].append(done)
        else:
            stack[-1].append(tok)
    while len(stack) > 1:               # unbalanced: close what is open
        done = stack.pop()
        stack[-1].append(done)
    return stack[0]


def show(e) -> str:
    """The SMT-LIB text of an s-expression (iterative: terms may be deep)."""
    out: List[str] = []
    todo: list = [e]
    while todo:
        x = todo.pop()
        if isinstance(x, str):
            out.append(x)
        elif isinstance(x, tuple):          # a closing parenthesis marker
            out.append(")")
        else:
            out.append("(")
            todo.append(("close",))
            for i, y in enumerate(reversed(x)):
                todo.append(y)
                if i < len(x) - 1:
                    todo.append(" ")
    return "".join(out)


def model_of(text: str) -> Dict[str, str]:
    """The nullary `define-fun`s in the output of a solver: name -> value text."""
    out: Dict[str, str] = {}
    todo = parse_all(text)
    while todo:
        e = todo.pop()
        if not isinstance(e, list):
            continue
        if len(e) == 5 and e[0] == "define-fun" and e[2] == []:
            out[e[1]] = show(e[4])
        else:
            todo.extend(e)
    return out


def answer_of(text: str) -> str:
    """The first answer line of a solver's output (sat, unsat, unknown), or ""."""
    for line in text.splitlines():
        w = line.strip()
        if w in ("sat", "unsat", "unknown"):
            return w
        if w.startswith("sat(") or w.startswith("sat ("):   # yicesQS: "sat((define-fun ...))"
            return "sat"
    return ""


# ------------------------------------------------------------------ yicesQS

_QUANT = ("forall", "exists")


def _rename(e, old: str, new: str):
    """`e` with the free occurrences of the symbol `old` replaced by `new` (iterative)."""
    def bound_here(x) -> bool:
        if not (isinstance(x, list) and len(x) >= 3 and isinstance(x[1], list)):
            return False
        if x[0] in _QUANT:
            return any(isinstance(b, list) and b and b[0] == old for b in x[1])
        return False

    if isinstance(e, str):
        return new if e == old else e
    root: list = []
    todo = [(e, root)]
    while todo:
        src, dst = todo.pop()
        if bound_here(src):
            dst.extend(src)                 # `old` is rebound: unchanged below
            continue
        if src and src[0] == "let" and len(src) == 3 and isinstance(src[1], list):
            binds = [b for b in src[1] if isinstance(b, list) and len(b) == 2]
            new_binds = [[b[0], _rename(b[1], old, new)] for b in binds]
            body = src[2] if any(b[0] == old for b in binds) else _rename(src[2], old, new)
            dst.extend(["let", new_binds, body])
            continue
        for x in src:
            if isinstance(x, str):
                dst.append(new if x == old else x)
            else:
                child: list = []
                dst.append(child)
                todo.append((x, child))
    return root


def _unname(e):
    """`e` without the annotations (! t :named n) (iterative)."""
    if isinstance(e, str):
        return e
    while isinstance(e, list) and e and e[0] == "!" and len(e) >= 2:
        e = e[1]
    if isinstance(e, str):
        return e
    root: list = []
    todo = [(e, root)]
    while todo:
        src, dst = todo.pop()
        for x in src:
            while isinstance(x, list) and x and x[0] == "!" and len(x) >= 2:
                x = x[1]
            if isinstance(x, str):
                dst.append(x)
            else:
                child: list = []
                dst.append(child)
                todo.append((x, child))
    return root


def _skolemize(e, positive: bool, fresh: Callable[[str, str], str], decls: List[str],
               expand: bool = False):
    """`e` with its outermost existentials (polarity `positive`) replaced by fresh
    constants, declared in `decls`."""
    if not isinstance(e, list) or not e:
        return e
    head = e[0]
    if head in _QUANT and len(e) == 3 and (head == "exists") == positive:
        body = e[2]
        for b in e[1]:
            if isinstance(b, list) and len(b) == 2 and isinstance(b[0], str):
                name = fresh(b[0], show(b[1]))
                decls.append(f"(declare-fun {name} () {show(b[1])})")
                body = _rename(body, b[0], name)
        return _skolemize(body, positive, fresh, decls, expand)
    if head in ("and", "or"):
        return [head] + [_skolemize(x, positive, fresh, decls, expand) for x in e[1:]]
    if head == "not" and len(e) == 2:
        return ["not", _skolemize(e[1], not positive, fresh, decls, expand)]
    if head == "=>" and len(e) >= 3:
        return (["=>"] + [_skolemize(x, not positive, fresh, decls, expand) for x in e[1:-1]]
                + [_skolemize(e[-1], positive, fresh, decls, expand)])
    if (expand and head == "=" and len(e) == 3
            and any(_boolean(x) and _quantified(x) for x in e[1:])):
        # with `expand`, a Boolean equality, whose arguments have both polarities, becomes two
        # implications: the positive occurrence of an existential becomes a constant, the
        # negative one stays a quantifier. yicesQS then answers get-model where it crashes on
        # the equality, but it can be much slower (2026-11-18), so this is a fallback
        a, b = e[1], e[2]
        return _skolemize(["and", ["=>", a, b], ["=>", b, a]], positive, fresh, decls, expand)
    return e


_CONNECTIVES = {"and", "or", "not", "=>", "xor", "exists", "forall"}


def _boolean(e) -> bool:
    return isinstance(e, list) and bool(e) and e[0] in _CONNECTIVES


def _quantified(e) -> bool:
    if not isinstance(e, list):
        return False
    stack = [e]
    while stack:
        x = stack.pop()
        if x and x[0] in _QUANT:
            return True
        stack.extend(y for y in x if isinstance(y, list))
    return False


def for_yicesqs(body: Sequence[str], expand: bool = False) -> List[str]:
    """The commands of a query rewritten for yicesQS (module docstring)."""
    out: List[str] = []
    used = set(_TOKEN.findall("\n".join(body)))
    count = [0]

    def fresh(base: str, sort: str) -> str:
        while True:
            count[0] += 1
            name = f"sk!{count[0]}"
            if name not in used:
                used.add(name)
                return name

    for text in body:
        if not text.lstrip().startswith("(assert"):
            out.append(text)
            continue
        try:
            [cmd] = parse_all(text)
            decls: List[str] = []
            f = _skolemize(_unname(cmd[1]), True, fresh, decls, expand)
            out.extend(decls)
            out.append(f"(assert {show(f)})")
        except (ValueError, IndexError, RecursionError):
            out.append(text)
    return out


# ------------------------------------------------------------------ running

def find(name: str) -> Optional[str]:
    """The binary of a backend, or None (`solvers.binary`)."""
    if name in Z3S:
        return solvers.binary("z3")
    return solvers.binary({"cvc5-mbqi": "cvc5", "n2l2-p": "n2l2"}.get(name, name))


def known(name: str) -> bool:
    """Whether `name` is a backend: one of `BACKENDS`, or a solver defined with
    --solver_command (`solvers.commands`)."""
    return name in BACKENDS or name in solvers.commands()


def raceable(name: str) -> bool:
    """Whether the backend `name` can run in parallel (`solve_parallel`): a defined solver
    answers in one run."""
    return name in PARALLEL or name in solvers.commands()


def _die_with_parent():
    """In the child: SIGKILL when the process that started it dies (prctl
    PR_SET_PDEATHSIG), so that a solver does not outlive an adapter that Kind 2 killed."""
    try:
        import ctypes
        ctypes.CDLL("libc.so.6", use_errno=True).prctl(1, 9)
    except (OSError, AttributeError):
        pass


def plain_run(cmd: List[str], timeout: float) -> Tuple[str, str, bool, Optional[int], int]:
    """Run `cmd` for at most `timeout` seconds: (stdout, stderr, killed at the limit, exit
    status, processes killed by the memory limit: 0 here). It is killed at the limit, and
    when this process dies. For a single-threaded caller (the adapter): the child runs
    `_die_with_parent` before it starts."""
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         errors="replace", preexec_fn=_die_with_parent)
    try:
        out, err = p.communicate(timeout=timeout)
        return out, err, False, p.returncode, 0
    except subprocess.TimeoutExpired:
        p.kill()
        out, err = p.communicate()
        return out, err, True, p.returncode, 0


def scoped_run(cmd: List[str], timeout: float) -> Tuple[str, str, bool, Optional[int], int]:
    """`plain_run` in a systemd scope with the memory limit of the tool (`kind2.run_command`;
    the exit status is not known)."""
    from . import kind2
    out, err, killed, oom = kind2.run_command(cmd, timeout)
    return out, err, killed, None, oom


def command(name: str, binary: str, path: str, timeout: float) -> List[str]:
    secs = max(1, ceil(timeout))
    if name in Z3S:
        return [binary, f"-T:{secs}", path]
    if name in ("cvc5", "cvc5-mbqi"):
        return ([binary] + KIND2_CVC5 + (MBQI_ALONE if name == "cvc5-mbqi" else [])
                + ["--produce-models", f"--tlimit={int(timeout * 1000)}", path])
    if name in ("n2l2", "n2l2-p"):
        return [binary] + (["-p"] if name == "n2l2-p" else []) + [
            "--print-model", "--timeout", f"{timeout:.3f}", path]
    if name == "yicesqs":
        return [binary, "-auto_portfolio", str(secs), path]
    argv = solvers.commands().get(name)
    if argv:                    # a defined solver: its template (`solvers.expand`)
        return [binary] + solvers.expand(argv, path, timeout)[1:]
    raise ValueError(f"unknown backend {name}")


def script(name: str, logic: str, body: Sequence[str], model: bool,
           expand: bool = False) -> str:
    lines = list(for_yicesqs(body, expand) if name == "yicesqs" else body)
    head = [] if name.startswith("n2l2") else ["(set-option :produce-models true)"]
    head.append(f"(set-logic {logic})")
    if name == "z3i":
        head.append("(push 1)")
    tail = ([f"(check-sat-using {NLQSAT})" if name == "z3-nlqsat" else "(check-sat)"]
            + (["(get-model)"] if model and not name.startswith("n2l2") else []))
    return "\n".join(head + lines + tail) + "\n"


def solve(name: str, logic: str, body: Sequence[str], timeout: float, model: bool = True,
          run: Callable = plain_run) -> Result:
    """`name` on the query (`body`: its declarations and assertions; `logic`), at most
    `timeout` seconds. `run(cmd, timeout)` runs the solver (`plain_run`, `scoped_run`)."""
    start = time.time()
    binary = find(name)
    if binary is None:
        return Result("unknown", note=f"{name} not found", wall=0.0)
    if name == "yicesqs" and model:
        # yicesQS crashes on get-model after unsat (2026-11-18), losing the answer: the
        # answer first, then the model of a sat query in a second run, and, if that gives
        # none, in a third run with the Boolean equalities expanded (`_skolemize`)
        first = _solve_once(name, binary, logic, body, timeout, False, run)
        if first.answer != "sat":
            return first
        for expand in (False, True):
            left = timeout - (time.time() - start)
            if left <= 0.5:
                break
            r = _solve_once(name, binary, logic, body, left, True, run, expand)
            if r.answer == "sat" and r.model:
                return Result("sat", r.model, time.time() - start)
        return Result("sat", {}, time.time() - start, "no model")
    return _solve_once(name, binary, logic, body, timeout, model, run)


def _solve_once(name: str, binary: str, logic: str, body: Sequence[str], timeout: float,
                model: bool, run: Callable, expand: bool = False) -> Result:
    start = time.time()
    with tempfile.TemporaryDirectory(prefix="kindhml_q_") as tmp:
        path = os.path.join(tmp, "query.smt2")
        with open(path, "w") as f:
            f.write(script(name, logic, body, model, expand))
        out, err, killed, code, oom = run(command(name, binary, path, timeout), timeout + 2)
    return _result(name, out, err, killed, code, oom, time.time() - start, timeout)


def _result(name: str, out: str, err: str, killed: bool, code: Optional[int], oom: int,
            wall: float, timeout: float) -> Result:
    """The result of a run of the backend `name` from its output."""
    a = answer_of(out)
    if a == "sat":
        text = out
        if name.startswith("n2l2"):
            m = re.search(r";; model-start(.*?);; model-end", out, re.S)
            text = m.group(1) if m else ""
        return Result("sat", model_of(text), wall)
    if a == "unsat":
        return Result("unsat", wall=wall)
    note = ("memory" if oom else
            "timeout" if killed or wall >= timeout - 0.5 else
            "crash" if code is not None and (code < 0 or code == 139) else
            "unknown" if a == "unknown" else
            (err.strip() or out.strip())[-160:].replace("\n", " ") or "no answer")
    return Result("unknown", wall=wall, note=note)


# backends that answer in one run, and so can run in parallel (`solve_parallel`); kind2z3 as
# its `external` participant
PARALLEL = ("z3", "z3i", "cvc5", "cvc5-mbqi", "n2l2", "n2l2-p", "kind2z3")
# the niceness of the backends of a parallel step after the first (KINDHML_ADAPTER_NICE, default
# 0): with 19, they take only the processor time that the first and the rest of the tool leave
NICE = int(os.environ.get("KINDHML_ADAPTER_NICE", "0") or 0)


def _nice_child():
    _die_with_parent()
    if NICE:
        os.nice(NICE)


@dataclass
class External:
    """A participant of `solve_parallel` that runs elsewhere (the adapter's z3 session): its
    output descriptor; `poll()`, called when that descriptor is readable, gives its answer
    once complete (else None); `stop()` ends its check early (an answer is not awaited)."""
    name: str
    fd: int
    poll: Callable[[], Optional[str]]
    stop: Callable[[], None]


def solve_parallel(names: Sequence[str], logic: str, body: Sequence[str], timeout: float,
                   accept: Callable[[str, Result], bool] = lambda name, r: True,
                   external: Optional[External] = None
                   ) -> Tuple[str, Result, List[Tuple[str, Result]]]:
    """The backends `names` (of `PARALLEL`) at once on the query, each for at most `timeout`
    seconds, until one answers unsat, or sat with a model that `accept(name, result)` takes;
    then the others are stopped (unknown, note "stopped"). Returns the name and result of that
    backend ("", unknown if none), and each backend's result in the order they ended. The
    backends after the first get the niceness `NICE`. With `external`, that participant
    (already started on the check) takes part too: its sat or unsat wins (without a model
    here), its unknown leaves the others running."""
    start = time.time()
    ended: List[Tuple[str, Result]] = []
    winner, best = "", Result("unknown", note="no answer")
    with tempfile.TemporaryDirectory(prefix="kindhml_q_") as tmp:
        procs: Dict[str, subprocess.Popen] = {}
        sel = selectors.DefaultSelector()
        out: Dict[str, List[bytes]] = {}
        pending = external is not None
        if external is not None:
            sel.register(external.fd, selectors.EVENT_READ, external.name)
        for name in names:
            binary = find(name)
            if binary is None:
                ended.append((name, Result("unknown", note=f"{name} not found")))
                continue
            path = os.path.join(tmp, f"{name}.smt2")
            with open(path, "w") as f:
                f.write(script(name, logic, body, True))
            err = open(os.path.join(tmp, f"{name}.err"), "w")
            procs[name] = subprocess.Popen(command(name, binary, path, timeout),
                                           stdout=subprocess.PIPE, stderr=err,
                                           preexec_fn=_die_with_parent if not procs
                                           else _nice_child)
            err.close()
            out[name] = []
            sel.register(procs[name].stdout, selectors.EVENT_READ, name)
        end = start + timeout + 2
        try:
            while (procs or pending) and not winner:
                left = end - time.time()
                if left <= 0:
                    break
                for key, _ in sel.select(left):
                    name = key.data
                    if external is not None and name == external.name:
                        got = external.poll()
                        if got is None:
                            continue
                        pending = False
                        sel.unregister(key.fileobj)
                        r = (Result(got, wall=time.time() - start)
                             if got in ("sat", "unsat", "unknown") else
                             Result("unknown", wall=time.time() - start,
                                    note=got[-160:].replace("\n", " ") or "no answer"))
                        ended.append((name, r))
                        if r.answer in ("sat", "unsat"):
                            winner, best = name, r
                            break
                        continue
                    chunk = os.read(key.fd, 1 << 16)
                    if chunk:
                        out[name].append(chunk)
                        continue
                    sel.unregister(key.fileobj)
                    p = procs.pop(name)
                    p.stdout.close()
                    code = p.wait()
                    with open(os.path.join(tmp, f"{name}.err")) as f:
                        err_text = f.read()
                    r = _result(name, b"".join(out[name]).decode(errors="replace"), err_text,
                                False, code, 0, time.time() - start, timeout)
                    ended.append((name, r))
                    if r.answer == "unsat" or (r.answer == "sat" and accept(name, r)):
                        winner, best = name, r
                        break
        finally:
            for name, p in procs.items():
                p.kill()
                p.wait()
                note = "stopped" if winner else "timeout"
                ended.append((name, Result("unknown", wall=time.time() - start, note=note)))
            for p in procs.values():
                p.stdout.close()
            if pending:
                external.stop()
                ended.append((external.name,
                              Result("unknown", wall=time.time() - start,
                                     note="stopped" if winner else "timeout")))
            sel.close()
    return winner, best, ended


def constants(body: Sequence[str]) -> Dict[str, str]:
    """The nullary constants declared in a query: name -> sort."""
    out: Dict[str, str] = {}
    for text in body:
        m = re.match(r"\(\s*declare-fun\s+(\|[^|]*\||[^\s()]+)\s*\(\s*\)\s*(.+)\)\s*$", text,
                     re.S) or re.match(r"\(\s*declare-const\s+(\|[^|]*\||[^\s()]+)\s+(.+)\)\s*$",
                                       text, re.S)
        if m:
            out[m.group(1)] = m.group(2).strip()
    return out


def check_model(logic: str, body: Sequence[str], model: Dict[str, str],
                timeout: float = MODEL_CHECK_SECONDS, run: Callable = plain_run) -> str:
    """"confirmed", "wrong" or "undecided": z3 on the query with the model's values of its
    constants asserted."""
    declared = constants(body)
    eqs = [f"(assert (= {n} {v}))" for n, v in model.items() if n in declared]
    r = solve("z3", logic, list(body) + eqs, timeout, model=False, run=run)
    return {"sat": "confirmed", "unsat": "wrong"}.get(r.answer, "undecided")


_NUM = r"\d+(?:\.\d+)?"
_ATOM = rf"(?:{_NUM}|\(\s*-\s*{_NUM}\s*\))"
_FRAC = rf"\(\s*/\s*{_ATOM}\s+{_ATOM}\s*\)"
LITERALS = {"Int": re.compile(r"\d+|\(\s*-\s*\d+\s*\)"),
            "Real": re.compile(rf"{_ATOM}|{_FRAC}|\(\s*-\s*{_FRAC}\s*\)"),
            "Bool": re.compile(r"true|false")}


def literal_model(body: Sequence[str], model: Dict[str, str]) -> Optional[Dict[str, str]]:
    """The model with each value of an Int, Real or Bool constant a literal ("-5" written
    "(- 5)"), or None if a value is not a literal or a constant that occurs in an assertion
    has no value (a constant in no assertion takes `default_value`, as any value satisfies
    the query)."""
    declared = constants(body)
    out = dict(model)
    for name, value in model.items():
        sort = declared.get(name, "").strip()
        if sort not in LITERALS:
            continue
        v = value.strip()
        if sort in ("Int", "Real") and re.fullmatch(rf"-{_NUM}", v):
            v = f"(- {v[1:]})"
        if not LITERALS[sort].fullmatch(v):
            return None
        out[name] = v
    missing = [n for n in declared if n not in model]
    if missing:
        text = "\n".join(t for t in body if t.lstrip().startswith("(assert"))
        for name in missing:
            if re.search(rf"(?<![^\s()]){re.escape(name)}(?![^\s()])", text):
                return None
    return out


DEFAULTS = {"Int": "0", "Real": "0.0", "Bool": "false"}


def default_value(sort: str) -> str:
    return DEFAULTS.get(sort.strip(), "0")
