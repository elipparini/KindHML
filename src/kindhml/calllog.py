"""A log of the solver calls of a run, to measure where the solver time goes (environment
variable KINDHML_CALL_LOG=DIR; off by default).

Each call of a solver appends one row to DIR/calls.csv: a run of Kind 2 (`kind2.run`), a
query of `direct.py` (`direct.Query.run`), and a query of the completion of fuzzer states
(`extend.py`, z3 in-process). Every process of a run (the tasks of `tests/run_all.py`, the
workers that they fork) appends to the same file, one `os.write` per row, so rows do not mix.
Logging changes nothing else.

Columns:
* start: the time the call started (seconds since the epoch); wall: its duration (s);
* pid; task: the contract (relative path) and the property, or "invariants" (`start_task`);
* role: the technique that made the call (`role`); stack: its callers, innermost first, as
  function:line, outside this module, `kind2.py` and `direct.py`;
* kind: kind2, direct or extend; solver; engines: Kind 2's --enable options ("" = all);
  cex: 1 if counterexamples were asked;
* budget: the time limit of the call (s); size: the bytes of the program or query;
* answer: for Kind 2 the count of each property status (e.g. "valid=1,unknown=2"), else the
  status of the query; flags: timed_out, memory_killed, stopped, front_end, errors=N."""

from __future__ import annotations

import csv
import io
import os
import sys
import time
from collections import Counter
from typing import Iterable, List, Optional

FIELDS = ["start", "wall", "pid", "task", "role", "stack", "kind", "solver", "engines", "cex",
          "budget", "size", "answer", "flags"]
_SKIP = {os.path.join(os.path.dirname(os.path.abspath(__file__)), x)
         for x in ("calllog.py", "kind2.py", "direct.py")}
_TASK = ""


def directory() -> Optional[str]:
    return os.environ.get("KINDHML_CALL_LOG") or None


def start_task(contract: str, what: str) -> None:
    """The calls that follow belong to `what` (a property, or "invariants") of `contract`."""
    global _TASK
    if contract:
        try:
            contract = os.path.relpath(contract)
        except ValueError:
            pass
    _TASK = f"{contract}:{what}" if contract else what


def current_task() -> str:
    return _TASK


def stack(depth: int = 6) -> List[str]:
    """The callers of the solver call, innermost first (function:line)."""
    out, f = [], sys._getframe(1)
    while f is not None and len(out) < depth:
        if os.path.abspath(f.f_code.co_filename) not in _SKIP:
            out.append(f"{f.f_code.co_name}:{f.f_lineno}")
        f = f.f_back
    return out


def role(kind: str, frames: List[str], engines: str) -> str:
    """The technique of a call, from its callers: houdini (a pass of Houdini,
    `_Invariants.attempt`), kind2-search (Kind 2's engines on the transition system), reach
    and confirm (BMC on the transition system: a state found by a check, the counterexample of
    a verdict), free (a check on free values of a property: `_free_run`, `_free_run_cex`, or a
    run with counterexamples of a refuted check), direct, extend."""
    if kind != "kind2":
        return kind
    names = [x.split(":")[0] for x in frames]
    if "attempt" in names:
        return "houdini"
    if "kind2_search" in names:
        return "kind2-search"
    if "_final_state" in names:
        return "confirm"
    if names and names[0] == "_rounds" and engines == "BMC":
        return "reach"
    return "free"


def engines_of(args: Optional[Iterable[str]]) -> str:
    args = list(args or [])
    return ",".join(args[i + 1] for i, a in enumerate(args[:-1]) if a == "--enable")


def record(kind: str, solver: str, start: float, budget: Optional[float], size: int,
           answer: str, flags: str = "", engines: str = "", cex: bool = False) -> None:
    """Append the row of one call (if the log is on)."""
    d = directory()
    if d is None:
        return
    frames = stack()
    row = dict(start=f"{start:.3f}", wall=f"{time.time() - start:.3f}", pid=os.getpid(),
               task=_TASK, role=role(kind, frames, engines), stack="<".join(frames),
               kind=kind, solver=solver, engines=engines, cex=int(cex),
               budget="" if budget is None else f"{budget:.3f}", size=size, answer=answer,
               flags=flags)
    try:
        os.makedirs(d, exist_ok=True)
        path = os.path.join(d, "calls.csv")
        try:                                # the header, written by the first process only
            fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o644)
            os.write(fd, (",".join(FIELDS) + "\n").encode())
            os.close(fd)
        except FileExistsError:
            pass
        out = io.StringIO()
        csv.DictWriter(out, fieldnames=FIELDS).writerow(row)
        fd = os.open(path, os.O_WRONLY | os.O_APPEND)
        try:
            os.write(fd, out.getvalue().encode())
        finally:
            os.close(fd)
    except OSError as e:
        print(f"calllog: {e}", file=sys.stderr)


def kind2_answer(out) -> tuple:
    """(answer, flags) of a `kind2.Kind2Output`."""
    counts = Counter(p.status for p in out.properties)
    answer = ",".join(f"{s}={n}" for s, n in sorted(counts.items()))
    flags = [x for x in ("timed_out", "memory_killed", "stopped", "front_end")
             if getattr(out, x, False)]
    if out.errors:
        flags.append(f"errors={len(out.errors)}")
    return answer, ",".join(flags)
