"""The SMT solvers of a run: options --solvers and --solver_command (DESIGN.md, "Solvers").

The user lists solvers, and the tool decides which of them each kind of check uses (`plan`).
The known solvers are z3, cvc5, n2l2 and yicesqs, located by `binary`: an environment variable
($Z3, $CVC5, $N2L2, $YICESQS), then their usual names on the PATH (z3 also next to the Python
interpreter, from the pip package z3-solver). Another solver is defined by a command line
(`--solver_command NAME=TEMPLATE`, the template with {file} and optionally {seconds} or {ms}):
it reads an SMT-LIB file and prints sat, unsat or unknown, and the model for (get-model). Such
a solver is reached through the adapter (`adapter.py`, `backends.py`), which gives it each
query of Kind 2 as a standalone file. Without --solvers, the list is the known solvers
installed (`detect`); a defined solver is always in the list.

z3 stays the tool's internal engine whatever the list: the extension step (`extend.py`), the
direct path (`direct.py`), the runs that rebuild counterexamples, and the checks of the models
of the other solvers (`backends.check_model`). It is a dependency of the tool.

The strategy (`plan`). The race R is one step of the adapter ("|", the first answer wins) of:
z3's session with Kind 2's commands (kind2z3) if z3 is listed; cvc5 with MBQI alone
(cvc5-mbqi) if cvc5 is listed; n2l2 and yicesqs only if cvc5 is not listed (`WITH_CVC5`;
yicesqs, which needs several runs per query, as a later step, reached only when the race
gives up before its time limit); every defined solver. When R is a single solver that Kind 2
runs itself (z3 or cvc5), the adapter is not used: the lists below are those used before the
option (`DEFAULTS`), restricted to the listed solvers. Otherwise, on integer contracts:

| role | solvers, in turn |
|---|---|
| Kind 2's search (`verify.kind2_search`) | cvc5, z3 (listed ones); none: R |
| checks on free values (`verify._free_run`) | R |
| the same with an existential over integers | cvc5-mbqi if cvc5 is listed, then R |
| Houdini | z3, cvc5 (listed ones); none: R |
| quantifier-free queries in the adapter | kind2z3 if z3 is listed, else R |

On real contracts, the lists before the option restricted to the listed z3 and cvc5, followed
by the race R' of the other solvers that read reals, if any. A role left without a solver (n2l2
alone, on a real contract) gets the tool's own z3. With z3 and cvc5, integer
contracts get the best configuration measured on the integer families (2026-11-21, run bc26:
4.6% less time than the lists before, the same verdicts), real contracts the lists before
(kept by the study of the real families, 2026-11-22: z3 decides the most of their quantified
queries, yicesqs only complements it). The variables KINDHML_AUTO_ORDER, KINDHML_FREE_SOLVERS,
KINDHML_INT_WITNESS_SOLVERS, KINDHML_HOUDINI_SOLVERS (default: KINDHML_FREE_SOLVERS if set)
and KINDHML_ADAPTER_QF override one role each (experiments).

The unsat answers of a defined solver are not checked (as those of every solver): its
soundness is the user's responsibility; its models are checked by z3.
"""

from __future__ import annotations

import json
import math
import os
import re
import shlex
import shutil
import sys
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

KNOWN = ("z3", "cvc5", "n2l2", "yicesqs")
_ENV = {"z3": "Z3", "cvc5": "CVC5", "n2l2": "N2L2", "yicesqs": "YICESQS"}
_PATH_NAMES = {"z3": ("z3",), "cvc5": ("cvc5",), "n2l2": ("n2l2", "n2l-rs"),
               "yicesqs": ("yicesqs", "yicesQS")}
# names that a defined solver cannot take: the backends of the adapter, and its syntax
_RESERVED = ("z3", "cvc5", "n2l2", "yicesqs", "kind2z3", "adapter")
# whether n2l2 and yicesqs take part when cvc5 is listed: in the race z3's session | cvc5-mbqi
# | n2l2 on the integer families, n2l2 answered no check first and the time was that of the
# race without it (2026-11-22, runs tri29 and bc26); so not for now (decided 2026-11-22)
WITH_CVC5 = False
# the lists before the option (`verify.py`), in turn
DEFAULTS = {"auto_order": ("cvc5", "z3"), "free": ("z3", "cvc5"),
            "int_witness": ("cvc5-mbqi", "z3"), "houdini": ("z3", "cvc5")}
COMMANDS_VAR = "KINDHML_SOLVER_COMMANDS"    # the defined solvers, for the adapter (JSON)


@dataclass(frozen=True)
class Config:
    listed: Tuple[str, ...]                 # the solvers of the run, in the user's order
    detected: bool                          # the known ones found by `detect`


@dataclass(frozen=True)
class Strategy:
    """The solvers of each role, as solver strings of `kind2.solver_args`."""
    auto_order: Tuple[str, ...]             # Kind 2's search, in turn
    free: Tuple[str, ...]                   # checks on free values, in turn
    int_witness: Tuple[str, ...]            # the same, with an existential over integers
    houdini: Tuple[str, ...]                # the passes of Houdini
    qf: str                                 # the chain of the adapter for quantifier-free queries


CONFIG: Optional[Config] = None
_CACHE: Dict[bool, Strategy] = {}


def commands() -> Dict[str, List[str]]:
    """The defined solvers: name -> command line template (from the environment, so that the
    adapter, started by Kind 2, sees them)."""
    text = os.environ.get(COMMANDS_VAR)
    return json.loads(text) if text else {}


def binary(name: str) -> Optional[str]:
    """The executable of a known or defined solver, or None."""
    if name in _ENV:
        found = [os.environ.get(_ENV[name])]
        if name == "z3":
            found.append(os.path.join(os.path.dirname(os.path.abspath(sys.executable)), "z3"))
        found += [shutil.which(x) for x in _PATH_NAMES[name]]
    else:
        argv = commands().get(name)
        if not argv:
            return None
        found = [argv[0] if os.sep in argv[0] else shutil.which(argv[0])]
    return next((c for c in found if c and os.path.isfile(c) and os.access(c, os.X_OK)), None)


def detect() -> List[str]:
    """The known solvers installed."""
    return [n for n in KNOWN if binary(n)]


def parse_list(text: str) -> List[str]:
    """"z3, cvc5" -> ["z3", "cvc5"] (a name once)."""
    out: List[str] = []
    for x in text.split(","):
        x = x.strip()
        x = x.lower() if x.lower() in KNOWN else x
        if not x:
            raise ValueError(f"an empty solver name in {text!r}")
        if x not in out:
            out.append(x)
    return out


def parse_command(text: str) -> Tuple[str, List[str]]:
    """"foo=foo --limit={seconds} {file}" -> ("foo", ["foo", "--limit={seconds}", "{file}"])."""
    name, sep, template = text.partition("=")
    name = name.strip()
    if not sep or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", name):
        raise ValueError(f"expected NAME=COMMAND, with a name of letters, digits, _ and -: "
                         f"{text!r}")
    if any(name.lower().startswith(r) for r in _RESERVED):
        raise ValueError(f"{name}: the name of a known solver or backend; choose another")
    argv = shlex.split(template)
    if not argv or not any("{file}" in a for a in argv):
        raise ValueError(f"the command of {name} needs {{file}}: {template!r}")
    return name, argv


def expand(argv: Sequence[str], path: str, seconds: float) -> List[str]:
    """A template with its file and time limit (whole seconds, at least 1; milliseconds)."""
    secs, ms = str(max(1, math.ceil(seconds))), str(max(1, int(seconds * 1000)))
    return [a.replace("{file}", path).replace("{seconds}", secs).replace("{ms}", ms)
            for a in argv]


def configure(listed: Optional[Sequence[str]] = None,
              defined: Sequence[str] = ()) -> Config:
    """The solvers of the run: `listed` (None: `detect`), and the solvers `defined` as
    "NAME=TEMPLATE", which join the list. Raises ValueError (unknown name, solver not found).
    Called once, before any fork (the workers inherit it)."""
    global CONFIG
    cmds = {**commands(), **dict(parse_command(d) for d in defined)}
    os.environ[COMMANDS_VAR] = json.dumps(cmds)
    names = detect() if listed is None else list(listed)
    names += [n for n in cmds if n not in names]
    for n in names:
        if n not in KNOWN and n not in cmds:
            raise ValueError(f"unknown solver {n}: define it with --solver_command "
                             f"'{n}=COMMAND {{file}}'")
        if binary(n) is None:
            raise ValueError(f"solver {n} not found" + (
                f" (set ${_ENV[n]} or put it on the PATH)" if n in _ENV else ""))
    if not names:
        raise ValueError("no SMT solver: install z3 or cvc5, or give --solvers")
    CONFIG = Config(tuple(names), listed is None)
    _CACHE.clear()
    return CONFIG


def current() -> Config:
    """The configuration of the run (`detect` if `configure` was not called)."""
    return CONFIG if CONFIG is not None else configure()


def plan(listed: Sequence[str], reals: bool) -> Strategy:
    """The solvers of each role for a contract with (`reals`) or without real numbers
    (module docstring)."""
    has = set(listed)
    defined = [n for n in listed if n not in KNOWN]
    alone = "cvc5" not in has or WITH_CVC5           # n2l2 and yicesqs take part
    names = (["kind2z3"] if "z3" in has else []) + (["cvc5-mbqi"] if "cvc5" in has else []) \
        + (["n2l2"] if "n2l2" in has and alone and not reals else []) + defined
    later = "yicesqs" in has and alone

    def chain(group: List[str]) -> str:
        return "+".join(x for x in ("|".join(group), "yicesqs" if later else "") if x)

    def native(order: Tuple[str, ...]) -> Tuple[str, ...]:
        return tuple(s for s in order if s.split("-")[0] in has)

    def made(*roles: Tuple[str, ...]) -> Strategy:
        # no listed solver reads the arithmetic of the contract (n2l2 alone on reals): the
        # tool's own z3
        return Strategy(*(r or ("z3",) for r in roles),
                        qf=("kind2z3" if "z3" in has
                            else chain([n for n in names if n != "kind2z3"]) or "z3"))

    if reals or (not later and len(names) <= 1 and set(names) <= {"kind2z3", "cvc5-mbqi"}):
        # Kind 2's own solvers, then the race of the others, if any
        others = [n for n in names if n not in ("kind2z3", "cvc5-mbqi")]
        tail = (f"adapter:{chain(others)}",) if others or later else ()
        return made(native(DEFAULTS["auto_order"]) or tail, native(DEFAULTS["free"]) + tail,
                    native(DEFAULTS["int_witness"]) + tail, native(DEFAULTS["houdini"]) or tail)
    race = (f"adapter:{chain(names)}",)
    return made(native(DEFAULTS["auto_order"]) or race, race,
                (("cvc5-mbqi",) if "cvc5" in has else ()) + race,
                native(DEFAULTS["houdini"]) or race)


def _env_list(var: str) -> Tuple[str, ...]:
    return tuple(x for x in os.environ.get(var, "").split(",") if x)


def strategy(reals: bool) -> Strategy:
    """`plan` for the solvers of the run, with the overrides of the environment variables."""
    if reals not in _CACHE:
        s = plan(current().listed, reals)
        free = _env_list("KINDHML_FREE_SOLVERS")
        _CACHE[reals] = Strategy(
            _env_list("KINDHML_AUTO_ORDER") or s.auto_order,
            free or s.free,
            _env_list("KINDHML_INT_WITNESS_SOLVERS") or s.int_witness,
            _env_list("KINDHML_HOUDINI_SOLVERS") or free or s.houdini,
            os.environ.get("KINDHML_ADAPTER_QF") or s.qf)
    return _CACHE[reals]


def describe() -> List[str]:
    """Lines for the log and info.txt: the solvers and the strategy of each kind of
    contract."""
    c = current()
    lines = [f"solvers: {', '.join(c.listed)}" + (" (detected)" if c.detected else "")]
    for name, argv in commands().items():
        lines.append(f"solver {name}: {shlex.join(argv)}")
    for reals in (False, True):
        s = strategy(reals)
        lines.append(f"strategy, {'real' if reals else 'integer'} contracts: search "
                     f"{','.join(s.auto_order)}; free {','.join(s.free)}; int witness "
                     f"{','.join(s.int_witness)}; Houdini {','.join(s.houdini)}; "
                     f"quantifier-free {s.qf}")
    return lines
