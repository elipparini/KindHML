"""An SMT solver for Kind 2 that answers each check-sat by running file-based solvers on its
standalone query (2026-11-18, the study of the solvers of each role). Kind 2 runs it as z3
(`--smt_solver z3 --z3_bin bin/smt-adapter`, `kind2.solver_args`); n2l2 and yicesQS, which
read a whole file before they answer, can then serve Kind 2.

Protocol (the commands Kind 2 sends, checked with its --smt_trace on 2026-11-18): set-option
(print-success, produce-models, produce-unsat-cores, produce-unsat-assumptions), set-logic,
set-info, declare-fun, define-fun, assert (with `:named` in IC3), push, pop, check-sat,
check-sat-assuming, check-sat-using (z3's limited check), get-value, get-model,
get-unsat-core, get-unsat-assumptions, get-info, echo, reset, exit. Each command is answered
as z3 answers it.

A check-sat: the standalone query of the assertions in scope (`smt_trace.standalone`: the
assertions guarded by activation literals that cannot be true are pruned, as in the queries of
`--smt_trace`), with the assumptions asserted, goes to a chain of backends (`backends.py`):
the chain for quantifier-free queries (KINDHML_ADAPTER_QF, default z3), else the chain of the
solver name (KINDHML_ADAPTER_CHAIN). A chain is a list of backends separated by "+", each but
the last with an optional time cap "@seconds" (e.g. "z3@1+n2l2-p"); a step may be several
backends separated by "|" that run in parallel until one of them answers (e.g. "z3|n2l2",
`backends.solve_parallel`; 2026-11-19, for the queries that n2l2 decides and z3 does not, and
the converse, without a time cap that suits neither); the backends that cannot
read the query (`backends.supports`: n2l2 reads only integer arithmetic) are skipped, and z3
answers if none is left. A sat answer of a backend other than z3 counts only if its model
gives literals, and a value to each constant of the assertions (`backends.literal_model`),
and, for yicesQS and cvc5, if z3 does not refute it (`backends.check_model`; n2l2 is trusted,
`backends.TRUSTED`); else the chain goes on. The time of a check is bounded by the deadline of the Kind 2 run
(KINDHML_ADAPTER_DEADLINE, seconds since the epoch) and by a limit of check-sat-using.

Answers that need the model: get-value of constants from the model (a constant that the model
leaves out takes a default value: z3 leaves out the constants whose value does not matter, the
other backends those of no assertion of the pruned query); of other terms,
by z3 on the definitions and the model. get-unsat-core: the names of the `:named` assertions in
scope (a core, not minimal); get-unsat-assumptions: the assumptions of the last check.

With KINDHML_CALL_LOG=DIR, each check-sat appends a row to DIR/adapter.csv (`LOG_FIELDS`): the
task and the role of the Kind 2 run (KINDHML_CALL_TASK, KINDHML_CALL_ROLE, set by `kind2.run`),
its call ("pid@start" of its row in calls.csv, KINDHML_CALL_ID), the logic and size of the
query, each backend's answer and time, and the answer given. Rows of DIR/adapter-events.csv
(`EVENT_FIELDS`) show the time outside these rows: "check-begin" when a check-sat arrives (a check without its row in adapter.csv was still running when Kind 2 ended);
"wait" when more than `SLOW_SECONDS` passed between an answer and the next command (Kind 2's own
work and the transfer; before the first command, Kind 2's start); "slow" when the adapter took
more than `SLOW_SECONDS` to answer a command other than a check; with the z3 session
(`Z3Session`), "z3-error" when z3 answered a command with an error, and "z3-restart" when z3
had ended and was started again.

Diagnosis (2026-11-19): with KINDHML_ADAPTER_KEEP=DIR, a check still running after
`KEEP_SECONDS` (KINDHML_ADAPTER_KEEP_SECONDS, default 3), or left unknown, is saved for a
replay: its standalone query,
DIR/<pid>-<check>.smt2 (as z3 gets it), and the commands of Kind 2 up to it, appended to
DIR/<pid>.session.smt2 (one file per adapter process; a comment `; check N` follows the N-th
check). DIR/keep.csv gets a row "in-flight" when a running check is saved (the adapter may be
killed before the check ends), and a row with the answer when it ends."""

from __future__ import annotations

import collections
import csv
import io
import os
import re
import select
import signal
import subprocess
import sys
import threading
import time
import traceback
from typing import Dict, List, Optional, Tuple

from . import backends as B
from . import smt_trace as T

LOG_FIELDS = ["start", "wall", "pid", "kind2_pid", "call", "task", "role", "check", "logic",
              "bytes", "trace", "answer", "model_check"]
EVENT_FIELDS = ["time", "wall", "pid", "kind2_pid", "call", "task", "role", "check", "event",
                "head", "bytes"]
SLOW_SECONDS = 0.2
KEEP_FIELDS = ["start", "wall", "pid", "call", "task", "role", "check", "logic", "bytes",
               "trace", "answer", "query", "session"]
KEEP_SECONDS = float(os.environ.get("KINDHML_ADAPTER_KEEP_SECONDS") or 3.0)


def parse_chain(text: str) -> List[Tuple[Tuple[str, ...], Optional[float]]]:
    """The steps of a chain: "z3@1+n2l2-p" -> [(("z3",), 1.0), (("n2l2-p",), None)];
    "z3|n2l2" -> [(("z3", "n2l2"), None)] (one step, the backends in parallel)."""
    out = []
    for part in [x for x in text.split("+") if x]:
        names, _, cap = part.partition("@")
        group = tuple(n for n in names.split("|") if n)
        for name in group:
            if not B.known(name):
                raise ValueError(f"unknown backend {name!r} in {text!r}")
            if len(group) > 1 and not B.raceable(name):
                raise ValueError(f"backend {name!r} cannot run in parallel, in {text!r}")
        out.append((group, float(cap) if cap else None))
    return out


def _uses_session(chain) -> bool:
    if any("kind2z3" in names for names, _ in chain[1:]):
        raise ValueError("kind2z3 can be only in the first step of a chain")
    return bool(chain) and "kind2z3" in chain[0][0]


def _head(text: str) -> str:
    m = re.match(r"\(\s*([^\s()]+)", text)
    return m.group(1) if m else ""


# the z3 session's share of the memory limit of its Kind 2 run (`kind2.memory_limit_mb`), which
# Kind 2, the adapter, z3 and the other backends share: above it z3 ends, instead of growing
# until the limit kills it, which left no memory to n2l2 (5.4 GB of 6 on lending_int
# Liquidation_defence, 2026-11-20); 0: no limit of its own
SESSION_MEMORY_SHARE = float(os.environ.get("KINDHML_ADAPTER_Z3_MEMORY_SHARE") or 0.5)
# at most so many posted commands without their answers read (z3's output must not fill its
# pipe while the adapter writes)
POST_MAX = 100


def session_memory_mb() -> int:
    if SESSION_MEMORY_SHARE <= 0:
        return 0
    from .kind2 import memory_limit_mb
    return max(int(SESSION_MEMORY_SHARE * memory_limit_mb()), 1)


# commands that change the state of a solver: a restarted session replays them
_STATE = ("set-option", "set-logic", "set-info", "declare-fun", "declare-const", "declare-sort",
          "define-fun", "define-sort", "define-fun-rec", "define-funs-rec", "assert", "push",
          "pop", "reset", "reset-assertions")


class Z3Session:
    """Kind 2's z3 kept by the adapter: the backend "kind2z3" (option B of 2026-11-20). It gets
    every command of Kind 2 as Kind 2 sends it, so that it keeps its incremental state (the
    adapter's other backends solve each check from scratch, which on Kind 2 inputs of several
    MB loses checks that this z3 decides in seconds); its answers to the checks it wins, and
    to the queries that follow (get-value, unsat cores), go to Kind 2 as they are. It runs with
    print-success on, so that each command has one answer. The commands other than checks and
    queries are posted (`post`): z3 parses them while the adapter parses them too, and their
    answers are read before the next check or query. A check that another backend wins is
    interrupted (SIGINT: z3 cancels the check and answers unknown); if z3 exits instead (the
    signal came as the check ended, or the memory limit killed it), it is started again and
    gets the commands that changed its state. With `memory_mb`, z3 ends at that much memory
    (-memory:, '(error "out of memory")'; its option memory_high_watermark_mb did not stop a
    check, z3 5.3.2, 2026-11-20), and is started again at the next command."""

    def __init__(self, args: List[str], memory_mb: int = 0):
        self.args = [a for a in args if not re.match(r"-T:", a)]   # the adapter has the limit
        self.memory_mb = memory_mb
        self.history: List[str] = []
        self.restarts = 0
        self.errors: List[str] = []         # the commands z3 answered with an error
        self.start()

    def start(self):
        binary = B.find("z3")
        if binary is None:
            raise FileNotFoundError("z3 not found for kind2z3")
        args = (self.args or ["-smt2", "-in"]) + (
            [f"-memory:{self.memory_mb}"] if self.memory_mb else [])
        self.proc = subprocess.Popen([binary] + args,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL,
                                     preexec_fn=B._die_with_parent)
        self.fd = self.proc.stdout.fileno()
        self.buf = b""
        self.eof = False
        self.checking = False
        self.waiting: collections.deque = collections.deque()   # heads of posted commands
        self.sync()
        for text in self.history:           # a restart: the state again
            self.write(text)
            self.read(None)

    def sync(self):
        """print-success on, and the answers read up to a marker (at the start, after a
        reset, which turns print-success off)."""
        self.write('(set-option :print-success true)\n(echo "kindhml-sync")')
        while True:
            got = self.read(60.0)
            if got.strip('"') == "kindhml-sync" or got == "":
                return

    def write(self, text: str):
        try:
            self.proc.stdin.write(text.encode() + b"\n")
            self.proc.stdin.flush()
        except (BrokenPipeError, OSError):
            self.eof = True                 # z3 ended: the next read gives ""

    def alive(self) -> bool:
        return not self.eof and self.proc.poll() is None

    def restart(self):
        self.close()
        self.restarts += 1
        self.start()

    def post(self, text: str):
        """`text` to z3 without waiting for its answer (read by `collect`); remembered if it
        changes z3's state."""
        head = _head(text)
        if head == "reset":
            self.send(text)
            return
        if not self.alive():
            self.restart()
        self.collect(block=len(self.waiting) >= POST_MAX)
        if head in _STATE:
            self.history.append(text)
        self.write(text)
        self.waiting.append(head)

    def collect(self, block: bool = True):
        """Reads the answers to the posted commands: all of them, or (not `block`) those z3
        has written. A command answered with an error goes to `errors`; if z3 ended, it
        starts again with its state."""
        while self.waiting:
            got = self.read(None if block else 0.0)
            if got == "":
                if self.alive():
                    return                  # not yet written
                self.waiting.clear()
                self.restart()
                return
            head = self.waiting.popleft()
            if got.startswith("(error"):
                self.errors.append(head)

    def send(self, text: str) -> str:
        """`text` to z3, and its answer ("" if z3 ended), after the answers to the posted
        commands; remembered if it changes z3's state. If z3 ended (a SIGINT that came after
        its check had ended), it starts again once with its state."""
        head = _head(text)
        self.collect()
        if not self.alive():
            self.restart()
        if head in _STATE:
            self.history.append(text)
        self.write(text)
        if head == "reset":
            self.history = []
            self.sync()
            return "success"
        got = self.read(None)
        if got == "" and not self.alive():
            self.restart()                  # the history has `text` if it changes the state
            if head in _STATE:
                return "success"
            self.write(text)
            got = self.read(None)
        return got

    def check(self, text: str):
        """Starts a check (its answer: `poll`, `read`), after the answers to the posted
        commands."""
        self.collect()
        if not self.alive():
            self.restart()
        self.write(text)
        self.checking = True

    def take(self) -> Optional[str]:
        """One complete answer from the buffer, or None."""
        buf, n = self.buf, len(self.buf)
        i = 0
        while i < n and buf[i] in b" \t\r\n":
            i += 1
        if i == n:
            return None
        if buf[i] == 0x28:                  # "(": up to the matching ")"
            depth, state, j = 0, "", i
            while j < n:
                ch = buf[j]
                if state == "string":
                    state = "" if ch == 0x22 else state
                elif state == "quoted":
                    state = "" if ch == 0x7C else state
                elif ch == 0x22:
                    state = "string"
                elif ch == 0x7C:
                    state = "quoted"
                elif ch == 0x28:
                    depth += 1
                elif ch == 0x29:
                    depth -= 1
                    if depth == 0:
                        self.buf = buf[j + 1:]
                        return buf[i:j + 1].decode(errors="replace")
                j += 1
            return None
        j = buf.find(b"\n", i)
        if j < 0:
            return None
        self.buf = buf[j + 1:]
        return buf[i:j].decode(errors="replace").strip()

    def poll(self) -> Optional[str]:
        """Reads what z3 wrote; its answer once complete ("" if z3 ended)."""
        got = self.take()
        if got is not None:
            self.checking = False
            return got
        chunk = os.read(self.fd, 1 << 16)
        if not chunk:
            self.eof, self.checking = True, False
            return ""
        self.buf += chunk
        got = self.take()
        if got is not None:
            self.checking = False
        return got

    def read(self, timeout: Optional[float]) -> str:
        """The next answer, waiting at most `timeout` seconds ("" if none or z3 ended); with
        timeout 0, an answer z3 has already written."""
        end = None if timeout is None else time.time() + timeout
        while True:
            got = self.take()
            if got is not None:
                self.checking = False
                return got
            if self.eof:
                return ""
            left = None if end is None else max(0.0, end - time.time())
            r, _, _ = select.select([self.fd], [], [], left)
            if r:
                got = self.poll()
                if got is not None:
                    return got
            elif end is not None:
                return ""

    def stop(self):
        """Ends a running check: SIGINT, then its answer is read and dropped; if z3 ended
        instead, it starts again with its state."""
        if not self.checking:
            return
        try:
            self.proc.send_signal(signal.SIGINT)
        except ProcessLookupError:
            pass
        while True:
            got = self.read(30.0)
            if got in ("sat", "unsat", "unknown") or got == "":
                break
        self.checking = False
        if got == "" or self.proc.poll() is not None:
            self.restart()

    def close(self):
        try:
            self.proc.kill()
            self.proc.wait()
        except OSError:
            pass


class Adapter:
    def __init__(self, chain: str, qf_chain: str, deadline: Optional[float],
                 out=sys.stdout, log_dir: Optional[str] = None,
                 keep_dir: Optional[str] = None, z3_args: Optional[List[str]] = None):
        self.chain = parse_chain(chain)
        self.qf_chain = parse_chain(qf_chain)
        self.z3_args = list(z3_args or [])
        self.session: Optional[Z3Session] = None
        self.uses_session = _uses_session(self.chain) or _uses_session(self.qf_chain)
        self.source = ""                    # who answered the last check: "kind2z3" or ""
        self.deadline = deadline
        self.out = out
        self.log_dir = log_dir
        self.keep_dir = keep_dir
        self.raw: List[str] = []            # Kind 2's commands, with keep_dir only
        self.saved = 0                      # how many of them are in the session file
        self.kept = 0                       # the last check saved
        self.print_success = False
        self.reset()

    def reset(self):
        self.commands: List[T.Command] = []
        self.frames: List[List[int]] = [[]]
        self.model: Dict[str, str] = {}
        self.body: List[str] = []
        self.logic = "ALL"
        self.last_assumptions: List[str] = []
        self.checks = 0

    # -------------------------------------------------------------- I/O

    def say(self, text: str):
        self.out.write(text + "\n")
        self.out.flush()

    def ok(self):
        if self.print_success:
            self.say("success")

    def handle(self, text: str) -> bool:
        """Answer one command; False after exit."""
        cmds, _ = T.parse(text)
        if not cmds:
            return True
        if self.keep_dir:
            self.raw.append(text)
        c = cmds[0]
        head = c.head
        if self.uses_session and self.forward(text, head):
            return True
        if head in T.DECLARATIONS or head == "assert":
            self.frames[-1].append(len(self.commands))
            self.commands.append(c)
            self.ok()
        elif head in ("push", "pop"):
            for _ in range(T._scope_count(c.text)):
                if head == "push":
                    self.frames.append([])
                elif len(self.frames) > 1:
                    self.frames.pop()
            self.ok()
        elif head in T.CHECKS:
            self.say(self.check(c))
        elif head == "get-value":
            self.say(self.get_value(c.text))
        elif head == "get-model":
            self.say("(\n" + "\n".join(f"  (define-fun {n} () {s} {self.value(n, s)})"
                                       for n, s in B.constants(self.body).items()) + "\n)")
        elif head == "get-unsat-core":
            self.say("(" + " ".join(self.named()) + ")")
        elif head == "get-unsat-assumptions":
            self.say("(" + " ".join(self.last_assumptions) + ")")
        elif head == "get-info":
            self.say('(:reason-unknown "incomplete")' if "reason-unknown" in c.text
                     else '(:name "kindhml-adapter")')
        elif head == "set-option":
            m = re.search(r":print-success\s+(\w+)", c.text)
            if m:
                self.print_success = m.group(1) == "true"
            self.ok()
        elif head == "echo":
            m = re.search(r'"(?:[^"]|"")*"', c.text)
            self.say(m.group() if m else '""')
        elif head in ("reset", "reset-assertions"):
            self.reset()
            self.ok()
        elif head == "exit":
            self.ok()
            return False
        else:                               # set-logic, set-info, ...
            self.ok()
        return True

    # -------------------------------------------------------------- z3 session

    MODEL_QUERIES = ("get-value", "get-model", "get-unsat-core", "get-unsat-assumptions")

    def z3(self) -> Z3Session:
        if self.session is None:
            self.session = Z3Session(self.z3_args, session_memory_mb())
        return self.session

    def z3_events(self, s: Z3Session, restarts: int, size: int):
        """Logs the commands z3 answered with an error, and its restarts since `restarts`."""
        for head in s.errors:
            self.event("z3-error", head, 0.0, size)
        s.errors.clear()
        if s.restarts > restarts:
            self.event("z3-restart", "", 0.0, s.restarts - restarts)

    def forward(self, text: str, head: str) -> bool:
        """Gives a command of Kind 2 to the z3 session (`Z3Session`); True if its answer is
        the one Kind 2 gets (a query about a check that z3 answered), False if the adapter
        answers as without the session."""
        if head in T.CHECKS or head == "get-info" or (
                head == "set-option" and ":print-success" in text):
            return False
        if head == "exit":
            if self.session is not None:
                self.session.close()
            return False
        s = self.z3()
        restarts = s.restarts
        if head in self.MODEL_QUERIES:
            if self.source != "kind2z3":
                return False                # z3 did not answer the check: the adapter does
            self.say(s.send(text))
            self.z3_events(s, restarts, 0)
            return True
        s.post(text)                        # z3 parses it while the adapter does
        self.z3_events(s, restarts, len(text))
        return False

    # -------------------------------------------------------------- checks

    def check(self, c: T.Command) -> str:
        start = time.time()
        self.checks += 1
        self.source = ""
        self.event("check-begin", c.head, 0.0, len(c.text))
        live = [i for f in self.frames for i in f]
        self.body, feats = T.standalone(self.commands, live, c)
        self.logic = T.logic_name(feats)
        self.model = {}
        self.last_assumptions = [s if pos else f"(not {s})" for s, pos in c.assumptions]
        limit = None
        if c.head == "check-sat-using":
            m = re.search(r"try-for\s+\S+\s+(\d+)", c.text)
            limit = int(m.group(1)) / 1000 if m else None
        end = start + (limit if limit is not None else 3600.0)
        if self.deadline is not None:
            end = min(end, self.deadline)
        chain = self.qf_chain if "Q" not in feats else self.chain
        chain = [(g, cap) for g, cap in
                 ((tuple(n for n in names if B.supports(n, feats)), cap) for names, cap in chain)
                 if g] or [(("z3",), None)]
        trace, answer, verdict = [], "unknown", ""
        timer = None
        if self.keep_dir:
            self.raw.append(f"; check {self.checks}")
            timer = threading.Timer(KEEP_SECONDS, self.keep, (start, "in-flight", []))
            timer.daemon = True
            timer.start()
        for k, (names, cap) in enumerate(chain):
            left = end - time.time()
            if left <= 0.05:
                break
            budget = min(left, cap) if cap is not None and k < len(chain) - 1 else left
            if len(names) > 1 or "kind2z3" in names:
                answer, verdict = self.parallel(names, budget, trace, c)
                if answer in ("sat", "unsat"):
                    break
                continue
            name = names[0]
            r = B.solve(name, self.logic, self.body, budget)
            trace.append(f"{name}:{r.answer}:{r.wall:.2f}" + (f":{r.note}" if r.note else ""))
            if r.answer == "sat" and r.note == "no model":
                continue                    # Kind 2 may ask for values: not usable
            if r.answer == "sat" and name not in B.Z3S:
                model = B.literal_model(self.body, r.model)
                if model is None:
                    trace[-1] += ":model-format"
                    continue
                r.model = model
            if r.answer == "sat" and name not in B.TRUSTED:
                verdict = B.check_model(self.logic, self.body, r.model,
                                        min(B.MODEL_CHECK_SECONDS, max(end - time.time(), 1)))
                if verdict == "wrong":
                    trace[-1] += ":model-wrong"
                    continue
            if r.answer in ("sat", "unsat"):
                answer, self.model = r.answer, r.model
                break
        self.log(start, answer, trace, verdict)
        if timer is not None:
            timer.cancel()
            timer.join()
            if self.kept == self.checks:    # saved while running: the final answer
                self.keep_row(start, answer, trace)
            elif answer == "unknown":
                self.keep(start, answer, trace)
        return answer

    def keep(self, start: float, answer: str, trace: List[str]):
        """Saves this check for a replay (KINDHML_ADAPTER_KEEP, module docstring); called by
        a timer while the check runs (answer "in-flight": the adapter may be killed before
        the check ends), or at its end."""
        try:
            os.makedirs(self.keep_dir, exist_ok=True)
            with open(os.path.join(self.keep_dir, f"{os.getpid()}.session.smt2"), "a") as f:
                f.write("\n".join(self.raw[self.saved:]) + "\n")
            self.saved = len(self.raw)
            with open(os.path.join(self.keep_dir, f"{os.getpid()}-{self.checks:04d}.smt2"),
                      "w") as f:
                f.write(B.script("z3", self.logic, self.body, model=False))
        except OSError as e:
            print(f"adapter keep: {e}", file=sys.stderr)
            return
        self.kept = self.checks
        self.keep_row(start, answer, trace)

    def keep_row(self, start: float, answer: str, trace: List[str]):
        session = f"{os.getpid()}.session.smt2"
        query = f"{os.getpid()}-{self.checks:04d}.smt2"
        row = dict(start=f"{start:.3f}", wall=f"{time.time() - start:.3f}", pid=os.getpid(),
                   call=os.environ.get("KINDHML_CALL_ID", ""),
                   task=os.environ.get("KINDHML_CALL_TASK", ""),
                   role=os.environ.get("KINDHML_CALL_ROLE", ""), check=self.checks,
                   logic=self.logic, bytes=sum(len(x) + 1 for x in self.body),
                   trace=";".join(trace), answer=answer, query=query, session=session)
        self._append("keep.csv", KEEP_FIELDS, row, self.keep_dir)

    def parallel(self, names: Tuple[str, ...], budget: float, trace: List[str],
                 c: Optional[T.Command] = None) -> Tuple[str, str]:
        """A step of backends in parallel (`backends.solve_parallel`): a sat answer counts
        as in a chain (a model of literals, and not refuted by z3, unless the backend is
        trusted). Its answer and the verdict of the model check; the model in `self.model`;
        one entry per backend in `trace`. With "kind2z3" among `names`, the z3 session gets
        the check `c` as Kind 2 sent it, and takes part (`backends.External`)."""
        external = None
        if "kind2z3" in names:
            s = self.z3()
            restarts = s.restarts
            s.check(c.text)
            self.z3_events(s, restarts, 0)
            external = B.External("kind2z3", s.fd, s.poll, s.stop)
            names = tuple(n for n in names if n != "kind2z3")
        verdicts: Dict[str, str] = {}
        end = time.time() + budget

        def accept(name: str, r: B.Result) -> bool:
            if r.note == "no model":
                return False
            if name in B.Z3S:
                return True
            model = B.literal_model(self.body, r.model)
            if model is None:
                verdicts[name] = "format"
                return False
            r.model = model
            if name in B.TRUSTED:
                return True
            verdicts[name] = B.check_model(self.logic, self.body, r.model,
                                           min(B.MODEL_CHECK_SECONDS,
                                               max(end - time.time(), 1)))
            return verdicts[name] != "wrong"

        winner, r, ended = B.solve_parallel(names, self.logic, self.body, budget, accept,
                                            external)
        for name, x in ended:
            v = verdicts.get(name)
            trace.append(f"{name}:{x.answer}:{x.wall:.2f}" + (f":{x.note}" if x.note else "")
                         + (f":model-{v}" if v in ("wrong", "format") else ""))
        if r.answer in ("sat", "unsat"):
            self.model = r.model
            self.source = "kind2z3" if winner == "kind2z3" else ""
            return r.answer, verdicts.get(winner, "")    # "" for a trusted backend
        return "unknown", ""

    def named(self) -> List[str]:
        live = [i for f in self.frames for i in f]
        out = []
        for i in live:
            t = self.commands[i].text
            if self.commands[i].head == "assert":
                out += re.findall(r":named\s+(\|[^|]*\||[^\s()]+)", t)
        return out

    def value(self, name: str, sort: str) -> str:
        v = self.model.get(name)
        return v if v is not None else B.default_value(sort)

    def sorts(self) -> Dict[str, str]:
        out: Dict[str, str] = {}
        for c in self.commands:
            if c.head in ("declare-fun", "declare-const"):
                out.update(B.constants([c.text]))
        return out

    def get_value(self, text: str) -> str:
        [cmd] = B.parse_all(text) or [[]]
        terms = cmd[1] if len(cmd) > 1 and isinstance(cmd[1], list) else []
        sorts = self.sorts()
        if all(isinstance(t, str) and t in sorts for t in terms):
            return "(" + " ".join(f"({t} {self.value(t, sorts[t])})" for t in terms) + ")"
        # other terms: z3 evaluates them on the declarations, definitions and the model
        defs = [c.text for c in self.commands if c.head in T.DECLARATIONS]
        eqs = [f"(assert (= {n} {self.value(n, s)}))" for n, s in sorts.items()]
        script = "\n".join(defs + eqs + ["(check-sat)", text]) + "\n"
        import tempfile
        with tempfile.TemporaryDirectory(prefix="kindhml_v_") as tmp:
            path = os.path.join(tmp, "values.smt2")
            with open(path, "w") as f:
                f.write(script)
            out = B.plain_run([B.find("z3"), "-T:10", path], 12)[0]
        lines = out.split("\n", 1)
        return lines[1].strip() if len(lines) > 1 and lines[0].strip() == "sat" else \
            "(error \"get-value\")"

    # -------------------------------------------------------------- log

    def log(self, start: float, answer: str, trace: List[str], verdict: str):
        if not self.log_dir:
            return
        row = dict(start=f"{start:.3f}", wall=f"{time.time() - start:.3f}", pid=os.getpid(),
                   kind2_pid=os.getppid(), call=os.environ.get("KINDHML_CALL_ID", ""),
                   task=os.environ.get("KINDHML_CALL_TASK", ""),
                   role=os.environ.get("KINDHML_CALL_ROLE", ""), check=self.checks,
                   logic=self.logic, bytes=sum(len(x) + 1 for x in self.body),
                   trace=";".join(trace), answer=answer, model_check=verdict)
        self._append("adapter.csv", LOG_FIELDS, row)

    def event(self, what: str, head: str, wall: float, size: int):
        if not self.log_dir:
            return
        row = dict(time=f"{time.time():.3f}", wall=f"{wall:.3f}", pid=os.getpid(),
                   kind2_pid=os.getppid(), call=os.environ.get("KINDHML_CALL_ID", ""),
                   task=os.environ.get("KINDHML_CALL_TASK", ""),
                   role=os.environ.get("KINDHML_CALL_ROLE", ""), check=self.checks,
                   event=what, head=head, bytes=size)
        self._append("adapter-events.csv", EVENT_FIELDS, row)

    def _append(self, name: str, fields: List[str], row: dict,
                directory: Optional[str] = None):
        try:
            directory = directory or self.log_dir
            os.makedirs(directory, exist_ok=True)
            path = os.path.join(directory, name)
            try:
                fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o644)
                os.write(fd, (",".join(fields) + "\n").encode())
                os.close(fd)
            except FileExistsError:
                pass
            buf = io.StringIO()
            csv.DictWriter(buf, fieldnames=fields).writerow(row)
            fd = os.open(path, os.O_WRONLY | os.O_APPEND)
            try:
                os.write(fd, buf.getvalue().encode())
            finally:
                os.close(fd)
        except OSError as e:
            print(f"adapter log: {e}", file=sys.stderr)


_SPECIAL = re.compile(rb'[();"|\n]')


def commands_of(stream):
    """The top-level s-expressions read from a binary stream, as they complete (a command is
    answered before the next one is read: Kind 2 waits for each answer). Only the characters
    that matter (parentheses, comments, strings, quoted symbols) are visited."""
    buf = b""
    depth, state, start, i = 0, "", 0, 0
    fd = stream.fileno()
    while True:
        chunk = os.read(fd, 1 << 16)
        if not chunk:
            return
        buf += chunk
        while True:
            m = _SPECIAL.search(buf, i)
            if m is None:
                i = len(buf)
                break
            ch, i = m.group(), m.end()
            if state == "comment":
                if ch == b"\n":
                    state = ""
            elif state == "string":
                if ch == b'"':
                    state = ""
            elif state == "quoted":
                if ch == b"|":
                    state = ""
            elif ch == b";":
                state = "comment"
            elif ch == b'"':
                state = "string"
            elif ch == b"|":
                state = "quoted"
            elif ch == b"(":
                if depth == 0:
                    start = m.start()
                depth += 1
            elif ch == b")" and depth > 0:
                depth -= 1
                if depth == 0:
                    yield buf[start:i].decode(errors="replace")
                    buf, i, start = buf[i:], 0, 0
        if depth == 0 and state == "":
            buf, i = b"", 0                 # whitespace between commands


def main(argv: List[str]) -> int:
    if any(a in ("-version", "--version") for a in argv):
        print("Z3 version 4.13.0 - 64 bit (kindhml adapter)")
        return 0
    deadline = os.environ.get("KINDHML_ADAPTER_DEADLINE")
    for a in argv:                          # z3's -T:n, a limit of the whole process
        m = re.match(r"-T:(\d+)", a)
        if m:
            t = time.time() + int(m.group(1))
            deadline = str(min(float(deadline), t)) if deadline else str(t)
    adapter = Adapter(os.environ.get("KINDHML_ADAPTER_CHAIN", "z3"),
                      os.environ.get("KINDHML_ADAPTER_QF", "z3"),
                      float(deadline) if deadline else None,
                      log_dir=os.environ.get("KINDHML_CALL_LOG") or None,
                      keep_dir=os.environ.get("KINDHML_ADAPTER_KEEP") or None,
                      z3_args=argv)
    sys.setrecursionlimit(100000)
    answered = time.time()                  # the end of the last answer
    for text in commands_of(sys.stdin.buffer):
        got = time.time()
        m = re.match(r"\(\s*([^\s()]+)", text)
        head = m.group(1) if m else ""
        if got - answered > SLOW_SECONDS:   # Kind 2's own work, and the transfer
            adapter.event("wait", head, got - answered, len(text))
        try:
            if not adapter.handle(text):
                break
            if head not in T.CHECKS and time.time() - got > SLOW_SECONDS:
                adapter.event("slow", head, time.time() - got, len(text))
        except Exception:                   # an answer Kind 2 can read, and the reason
            traceback.print_exc(file=sys.stderr)
            head = text.lstrip("( \n")[:24]
            adapter.say("unknown" if head.startswith("check-sat") else
                        '(error "kindhml adapter")')
        answered = time.time()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
