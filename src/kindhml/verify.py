"""The verification pipeline: source file -> Lustre -> Kind 2 -> verdict."""

from __future__ import annotations

import csv
import math
import os
import time
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import (Callable, Dict, FrozenSet, Generator, List, Optional, Sequence, Tuple,
                    Union)

from . import certificate
from . import derivation
from . import kind2
from .colors import PLAIN, Palette
from . import lustre as L
from . import pretty
from .builder import parse, parse_spec
from . import lustre_subst
from . import numwit
from . import parallel
from . import solvers
from .encode_formula import EncodingTimeout, FormulaEncoder, _has_method_variable
from .encode_trans import BALANCE, Encoder, param_var, proc_const, summed_maps
from .errors import KindHMLError
from .concrete import (describe_tx, python_value, state_from_values, state_literal,
                       state_paths)
from .cutoff import Cutoff, OutOfFragment, Scanner, idle_users
from . import direct
from . import witness
from . import chains
from . import enumeration
from . import extend
from . import robust
from .split import Splitter
from .fuzz import Fuzzer, has_witness, locations, weakened as fuzz_weakened
from .invariants import (UNGUARDED, Checks, describe_state, final_values, python_constant,
                         state_values, unguarded_variants)
from .invgen import (candidates as invariant_templates, generate as generate_invariants,
                     minimize as minimize_invariants, named as templates_named)
from .model import System
from .reference import Revert
from .typecheck import check
from . import syntax as S


# The files of a benchmark family (a directory of contracts with shared properties; see
# contracts/README.md).
SPEC = "spec.hml"
LEMMAS_FILE = "lemmas.hml"
GROUNDTRUTH = "groundtruth.csv"
EXPECTED = {"true": True, "false": False, "unknown": None}


def load(path: str, lemmas: bool = True):
    """Parse and type-check a contract file. Returns the resolved program and the warnings.

    A file outside a family holds its properties, with the ground truth in `@groundtruth`
    comments. In a family, the contract file holds no properties: they are those of spec.hml,
    then those of <stem>.hml (if present), which replace the properties of the same name; with
    `lemmas`, the invariants of lemmas.hml (if present) follow. The ground truth of the
    properties comes from groundtruth.csv."""
    with open(path) as f:
        program = parse(f.read())
    folder = os.path.dirname(path)
    if os.path.exists(os.path.join(folder, SPEC)):
        if program.properties:
            raise KindHMLError(f"{path}: a contract of a family has no properties (they are in"
                               f" {SPEC})")
        program = replace(program, properties=family_properties(path, lemmas))
    return check(program)


def family_properties(path: str, lemmas: bool = True) -> Tuple[S.Property, ...]:
    """The raw properties of the contract `path` of a family (see `load`)."""
    folder = os.path.dirname(path)
    properties = {r.name: r for r in _spec(os.path.join(folder, SPEC))}
    override = os.path.join(folder, stem(path) + ".hml")
    if os.path.exists(override):
        properties.update((r.name, r) for r in _spec(override))
    expected = groundtruth(folder).get(os.path.basename(path), {})
    out = [replace(r, groundtruth=expected.get(r.name)) for r in properties.values()]
    lemma_file = os.path.join(folder, LEMMAS_FILE)
    if lemmas and os.path.exists(lemma_file):
        for r in _spec(lemma_file):
            if not r.invariant:
                raise KindHMLError(f"{r.name} is not an invariant (a lemma is)", r.pos)
            out.append(replace(r, groundtruth=None, lemma=True))
    return tuple(out)


def _spec(path: str) -> Tuple[S.Property, ...]:
    with open(path) as f:
        return parse_spec(f.read(), path)


def groundtruth(folder: str) -> Dict[str, Dict[str, Optional[bool]]]:
    """The ground truth of a family: contract file -> property -> expected verdict (None:
    unknown), from groundtruth.csv (columns contract, property, expected, note)."""
    out: Dict[str, Dict[str, Optional[bool]]] = {}
    path = os.path.join(folder, GROUNDTRUTH)
    if not os.path.exists(path):
        return out
    with open(path, newline="") as f:
        for n, row in enumerate(csv.DictReader(f), start=2):
            if row["expected"] not in EXPECTED:
                raise KindHMLError(f"{path}, line {n}: expected must be one of"
                                   f" {', '.join(EXPECTED)}")
            out.setdefault(row["contract"], {})[row["property"]] = EXPECTED[row["expected"]]
    return out


def tasks(program: S.Program) -> List[S.Property]:
    """The properties to verify: all of them but the lemmas."""
    return [r for r in program.properties if not r.lemma]


DEFAULT_MODE = "inline"
AUTO_ORDER = tuple(os.environ.get("KINDHML_AUTO_ORDER", "cvc5,z3").split(","))
DEFAULT_EXPAND = ("address", "method")


LEMMAS = os.environ.get("KINDHML_LEMMAS", "1") != "0"
# the completion of fuzzer states by the solver (`extend.py`); KINDHML_COMPLETION=0 turns it
# off (comparisons)
COMPLETION = os.environ.get("KINDHML_COMPLETION", "1") != "0"


# the invariants proved by Houdini in the program of Kind 2 on the transition system
# (`lustre_for`, `_rounds`): none, as assertions, or as one property (their conjunction)
KIND2_INVARIANTS = ("none", "assert", "property")
HOUDINI_PROPERTY = "_houdini_invariants"


def lustre_for(program: S.Program, prop: S.Property, n_users: int, mode: str = DEFAULT_MODE,
               expand=DEFAULT_EXPAND, lemmas: bool = LEMMAS, ghost_sums: bool = False,
               assumed: Sequence[S.Property] = (), assume_as: str = "assert") -> str:
    """The Lustre program checking `prop`: the transition system (Init, Trans) and the
    property (∧_C constructed_C) → Φ(φ). With `lemmas`, also quantifier-free invariants of
    every system (balances are nonnegative), which Kind 2 proves first and then uses to
    strengthen the induction for the property (its invariant generator does not work on
    quantified properties). With `ghost_sums`, sum(m) is a state variable.

    `assumed`: invariants proved by Houdini for the system with `n_users` users. With them,
    the premise of the steps of Houdini (`Checks.step_conj_checks`): these invariants, the
    built-in lemmas, the default fields of the contracts not constructed (`Checks.defaults`)
    and the bounds on the sums (`Checks.sum_axioms`), encoded as in Houdini's checks. Each
    holds in every reachable state (the sums are those of the maps there); without the
    defaults, an unconstructed contract with any fields refutes the induction of the
    invariants for every k. The premise is added (`assume_as`) as a Lustre assertion, which
    Kind 2 assumes in every state, or as one property, which Kind 2 proves (by induction,
    since Houdini proved its steps) and then uses. An assertion that holds in every reachable
    state removes no path: the counterexamples are the same, and k-induction assumes the
    premise at every step of its paths. The invariants are properties of the program of the
    encoder, so that their sums are state variables too (with `ghost_sums`): these only record
    the sums of the maps, so the reachable values of the other variables are the same."""
    extra = tuple(r for r in assumed if r not in program.properties)
    if prop not in program.properties:
        extra += (prop,)                                    # for its sums
    if extra:
        program = replace(program, properties=program.properties + extra)
    checks = Checks(program, n_users, mode, expand, ghost_sums) if assumed else None
    enc = checks.enc if checks else Encoder(System.make(program, n_users, ghost_sums))
    fenc = checks.fenc if checks else FormulaEncoder(enc, mode, tuple(expand))
    prog, main = enc.program()
    if lemmas:
        main.properties += enc.lemmas()
    if checks:
        st, names = L.Var("s"), checks.axioms + [r.name for r in assumed]
        premise = L.conj([checks.candidates[n](st) for n in names]
                         + [checks.defaults(st), checks.sum_axioms(names, st)])
        if assume_as == "assert":
            main.asserts.append(premise)
        else:
            main.properties.append((HOUDINI_PROPERTY, premise))
    main.properties.append((prop.name, fenc.prop(prop)))
    return prog.render()


def proved_formulas(program: S.Program, user_invariants: bool,
                    names: Sequence[str]) -> List[S.Property]:
    """The invariants named `names` (proved by a Houdini of `program`, `_Invariants.make`):
    the declared ones and the generated ones, rebuilt from their names (`invgen.named`), but
    the generated ones implied by others (as `_Invariants.assumed`); not the built-in
    lemmas, which hold in every system (`lustre_for` adds them as properties)."""
    declared = {r.name: r for r in _declared(program, user_invariants) if r.invariant}
    generated, keys = templates_named(program, [n for n in names if n not in declared])
    kept = set(minimize_invariants([keys[r.name] for r in generated]))
    return ([declared[n] for n in names if n in declared]
            + [r for r in generated if keys[r.name] in kept])


@dataclass
class Outcome:
    prop: S.Property
    result: Optional[kind2.PropertyResult]
    errors: List[str]
    solver: str = ""
    method: str = ""                 # kind2 | invariants | inductive | reach (see verify)
    cti: str = ""                    # a free state refuting the property, possibly unreachable
    memory_killed: bool = False
    trace: str = ""                  # method fuzz: the transactions reaching the counterexample
    scope: str = ""                  # the numbers of users of the verdict, or what the run
                                     # established without one (Sect. 7.6)
    true_for: str = ""               # no verdict: the numbers of users of the proofs
                                     # ("up to 2 users and for every n >= 4 users")
    users_from: Optional[int] = None    # parameterized mode: the verdict holds for every
                                        # number of users from this one on
    users: Optional[int] = None      # a counterexample of the fuzzer: its number of users
                                     # (that of its side, unless guided by another side)
    stopped: bool = False            # Kind 2 stopped by its caller (`kind2_search`)
    # a counterexample with a trace: its initial state (`certificate.initial_json`), printed
    # with the trace, also without --certificate
    initial: Optional[dict] = None
    # with --certificate: the certificate of a verdict (`certificate.py`, CERTIFICATES.md), JSON
    # values only (it crosses the pipes of `parallel.py`)
    certificate: Optional[dict] = None

    @property
    def status(self) -> str:
        return self.result.status if self.result else "error"

    def groundtruth_check(self) -> str:
        gt = self.prop.groundtruth
        if gt is None:
            return "no ground truth"
        if self.status == "valid":
            return "OK" if gt else "NOT OK"
        if self.status == "invalid":
            return "NOT OK" if gt else "OK"
        if self.true_for and gt and self.status != "error":
            return f"OK-{self.true_for}"
        if self.result and self.result.true_up_to is not None and gt:
            return f"OK-up to {self.result.true_up_to}"
        return "unknown"

    def describe(self, c: Palette = PLAIN) -> str:
        """One line on the verdict (and its traces); `c` colors it for a terminal."""
        what = (self.result.describe(c) if self.result
                else c.magenta("; ".join(self.errors) or "no result"))
        if self.true_for and f"true {self.true_for}" not in self.scope:
            what += f", true {self.true_for}"
        how = "/".join(x for x in (self.method, self.solver) if x)
        how = c.dim(f" [{how}]") if how else ""
        scope = f" ({self.scope})" if self.scope else ""
        line = (f"{c.bold(self.prop.name)}: {what}{how}{scope} (ground truth:"
                f" {c.groundtruth(self.groundtruth_check())})")
        if self.initial:
            line += f"\n    {c.cyan('initial state:')} {certificate.initial_line(self.initial)}"
        if self.trace:
            line += f"\n    {c.cyan('counterexample reached by:')} {self.trace}"
        if self.cti and self.status not in ("valid", "invalid"):
            line += (f"\n    {c.cyan('counterexample to induction')} (possibly unreachable;"
                     f" consider stronger invariants): {self.cti}")
        return line


STRATEGIES = ("portfolio", "kind2")
FIRST_BUDGET = 4.0                  # seconds per task in the first round; doubled each round
CHAIN_FIRST_ROUND = 30.0            # seconds of the first round of `_chain_rounds`
PENDING_MAX = 2                     # undecided candidates of the fuzzer kept for later rounds
PENDING_TRIES = 2                   # and the rounds in which each is checked again
PENDING_SHARE = 0.5                 # at most this part of a fuzz window, the rest searches
KIND2_LARGE = 4_000_000             # characters: a large program of Kind 2 (`_rounds`)
KIND2_SHARE = 4                     # without a time limit, Kind 2 gets 4 budgets per round
# the partial instances of a property get at most this many budgets per round of the proof
# task, after the attempts on the property (`_rounds`, `partial_round`): as many as the direct
# checks of the property with two premise sets
PARTIAL_SHARE = 6
# the partial instances are also checked with all the assumed invariants as premises, after the
# sets of `Checks.premises` (`_rounds`, `partial_round`); off with
# KINDHML_PARTIAL_ALL_PREMISES=0, for comparisons
PARTIAL_ALL_PREMISES = os.environ.get("KINDHML_PARTIAL_ALL_PREMISES", "1") != "0"
# a short first cycle of the partial instances before the first attempts on the property after
# Houdini (`_rounds`), with KINDHML_PARTIAL_FIRST=1. Off by default: it decided no row, and
# cost 40-75 s on false rows (amm Sandwich_slippage, runs s3reg and s3ctl, 2026-12-14)
PARTIAL_FIRST = os.environ.get("KINDHML_PARTIAL_FIRST", "0") != "0"
INVGEN_SECONDS = 2.0                # random testing that filters the generated invariants
STUCK_AFTER = 16.0                  # Houdini drops generated candidates undecided after this
# and the candidates of the file after this: otherwise a step that no solver decides keeps
# Houdini from ending
DECLARED_STUCK_AFTER = 8 * STUCK_AFTER
STORED = "houdini progress"         # context[(STORED, key)]: a Houdini of another process
LIGHT_ENGINES = ["--enable", "BMC", "--enable", "IND"]
# The solvers of each kind of check come from the solvers of the run (`solvers.strategy`,
# `_strategy`); the lists below are those before that option, with z3 and cvc5 (z3 first in
# the checks on free values: nlsat for nonlinear real queries), and the defaults of
# `_free_run`, `_free_run_cex`, `_free_run_all`. The variables override them (`solvers.py`).
FREE_SOLVERS = tuple(os.environ.get("KINDHML_FREE_SOLVERS", "z3,cvc5").split(","))
HOUDINI_SOLVERS = tuple(os.environ.get("KINDHML_HOUDINI_SOLVERS", ",".join(FREE_SOLVERS))
                        .split(","))
# the checks on free values of a property with an existential over integers: cvc5 with MBQI
# alone (`kind2.cvc5_mbqi`), whose hard queries are satisfiable (DESIGN.md, "Solvers"); z3
# timed out on 3 of 7 such checks of the AMM, cvc5-mbqi decided all 7 in 0.1 s (2026-11-02)
INT_WITNESS_SOLVERS = tuple(os.environ.get("KINDHML_INT_WITNESS_SOLVERS",
                                           "cvc5-mbqi,z3").split(","))
# the solver adapter of Kind 2 ("adapter:CHAIN" in the lists above) only on Kind 2 inputs of at
# most this many MB (0: no limit; `_solvers_for`). The adapter gives each check to its solvers
# as a standalone query, solved from scratch, where Kind 2's own z3 reuses its earlier work:
# on the integer families (2026-11-20, runs base1 and f13), free checks of Kind 2 inputs under
# 250 KB took 2,978 s with the adapter against 6,585 s without, of 1.5 MB or more 4,134 s
# against 2,002 s, and the same between (the limit 1 MB is chosen from these runs)
ADAPTER_MAX_MB = float(os.environ.get("KINDHML_ADAPTER_MAX_MB") or 0)
# parameterized mode: the budget of each step confirming that a counterexample found extends
# to more users (its final state, its check with other balances), even after the time limit
CONFIRM_SECONDS = 10.0


# The numbers of users of a check (DESIGN.md, Sect. 7.6): "exact", the number n asked for;
# "parameterized", the cutoff of each check if it is at most n (the verdicts then hold for
# every number of users from the cutoff on); "combined" (default), both, in alternating rounds,
# until a verdict for n. The number of users ANY asks for a verdict for every n >= 1.
USERS_MODES = ("combined", "exact", "parameterized")
DEFAULT_USERS_MODE = "combined"
ANY = "any"
Users = Union[int, str]


def parse_users(text: str) -> Users:
    """A number of users (at least 1) or ANY. Raises ValueError."""
    if text == ANY:
        return ANY
    n = int(text)
    if n < 1:
        raise ValueError(f"the number of users must be at least 1, or {ANY}")
    return n


def users_mode_of(users_mode: Optional[str], parameterized: bool = False) -> str:
    """The users mode asked for: `users_mode`, else "parameterized" if `parameterized` (the
    former option), else the default."""
    mode = users_mode or ("parameterized" if parameterized else DEFAULT_USERS_MODE)
    if mode not in USERS_MODES:
        raise KindHMLError(f"unknown users mode '{mode}' (one of {', '.join(USERS_MODES)})")
    return mode


@dataclass
class _Side:
    """One number of users of the check of a property (DESIGN.md, Sect. 7.6), run in rounds
    by the generator `_rounds`."""
    users: int                       # the users of the check (the cutoff, with ghost sums)
    ghost: bool                      # sums as state variables (parameterized mode)
    goal: Optional[int]              # the users the verdict is about; None: every n >= 1
    climb: bool = False              # after a proof by Kind 2 with fewer users than goal, Kind 2
                                     # goes on with one more user (parameterized mode only)
    kind2: bool = True               # whether the side runs Kind 2 on the transition system
    search: bool = True              # whether it searches for counterexamples (reach, fuzz)
    alone: Callable[[], bool] = lambda: True    # whether Kind 2 may get all the time left
    gen: Optional[Generator] = None
    outcome: Optional[Outcome] = None
    prop: Optional[S.Property] = None   # for the outcome of an encoding stopped at the limit
    # the generator of a lane of the side (`_Lane`; None: all its tasks), for `parallel.py`;
    # None for a side that is not run by `_rounds`
    make_gen: Optional[Callable[..., Generator]] = None
    # the task groups of the side, in the order they are split into lanes (`parallel.py`)
    lanes: List[FrozenSet[str]] = field(default_factory=list)
    # a worker of the parallel driver sends the facts of the side to the other sides with it
    # (the targets of the witness side); None: `context` holds them (`_witness_rounds`)
    publish: Optional[Callable[[dict], None]] = None


PROOF_LANE = frozenset({"invariants", "proof", "reach"})


@dataclass
class _Lane:
    """The tasks of a side that one worker runs (`parallel.py`, DESIGN.md Sect. 6, "Several
    cores"), with its board: `pull()` gives the facts published by the other lanes of the
    side since the last call, `publish(fact)` sends one, `waiting()` tells whether facts
    are waiting (a search window is then cut short), and `peek()` gives them without taking
    them. The facts: the counterexample to induction of the proof lane (keys target_users,
    guide, inputs, cti, direct), {"searching": False} after a proof by Kind 2 with fewer users
    (climb), and {"proved": {key: (proved, users)}} when the Houdini `key` of the proof lane
    has ended (sent by the coordinator, `parallel.Coordinator._relay`)."""
    tasks: FrozenSet[str]
    pull: Callable[[], List[dict]] = lambda: []
    publish: Callable[[dict], None] = lambda fact: None
    waiting: Callable[[], bool] = lambda: False
    peek: Callable[[], List[dict]] = lambda: []


def verify(program: S.Program, prop: S.Property, n_users: Users, timeout: Optional[float],
           mode: str = DEFAULT_MODE, expand=DEFAULT_EXPAND, lus_path: Optional[str] = None,
           extra_args: Optional[List[str]] = None, solver: str = "auto",
           certify: bool = False, strategy: str = "portfolio",
           context: Optional[dict] = None, invgen: bool = True,
           user_invariants: bool = True, parameterized: bool = False,
           users_mode: Optional[str] = None, cores: Optional[int] = None,
           kind2_invariants: str = "none") -> Outcome:
    """Check one property within `timeout` seconds (None or 0: no limit, the search goes on until
    there is a verdict), for `n_users` users, or for every number of users if `n_users` is
    ANY. With `certify` (option --certificate), a verdict comes with its certificate
    (`Outcome.certificate`, CERTIFICATES.md; slower: Kind 2 then builds its counterexamples,
    and the refutation of a counterexample is computed again for its certificate). With `cores`
    N >= 2, the sides run in parallel on N CPUs of the affinity set of this process
    (`parallel.py`); otherwise in this process, one round each in turn.

    Strategy "kind2": Kind 2 on (Init, Trans) and Φ(φ) with n_users users (`kind2_search`).
    Strategy "portfolio" (default): the sides of the users mode (`users_mode_of`), each one
    number of users run by `_rounds`, advanced one round at a time in turn (`_drive_one`,
    `_drive_combined`, `_drive_any`).

    The encoders stop at the time limit too (`lustre_subst.DEADLINE`): the encoding of
    nested modalities once took hours, while the time limit was only checked between steps."""
    saved = lustre_subst.DEADLINE
    lustre_subst.DEADLINE = time.time() + timeout if timeout else None
    try:
        return _verify(program, prop, n_users, timeout, mode, expand, lus_path, extra_args,
                       solver, certify, strategy, context, invgen, user_invariants,
                       parameterized,
                       users_mode, cores, kind2_invariants)
    except EncodingTimeout as e:
        return Outcome(prop, kind2.PropertyResult(prop.name, "unknown"), [e.message])
    finally:
        lustre_subst.DEADLINE = saved


def _verify(program, prop, n_users, timeout, mode, expand, lus_path, extra_args, solver,
            certify,
            strategy, context, invgen, user_invariants, parameterized, users_mode,
            cores=None, kind2_invariants="none") -> Outcome:
    """`verify`, without the time limit of the encoders."""
    if context is None:
        context = {}
    users_mode = users_mode_of(users_mode, parameterized)
    if n_users == ANY and (strategy == "kind2" or users_mode == "parameterized"):
        raise KindHMLError(f"{ANY} number of users needs strategy portfolio and users mode"
                           " combined or exact")
    start = time.time()
    deadline = start + timeout if timeout else None
    if lus_path:
        users, ghost = kind2_target(context, program, prop, n_users, users_mode, mode, expand,
                                    invgen, user_invariants)
        with open(lus_path, "w") as f:
            f.write(lustre_for(program, prop, users, mode, expand, ghost_sums=ghost))
    if strategy == "kind2":
        o = kind2_search(prop, lustre_for(program, prop, n_users, mode, expand),
                         timeout or None, extra_args, solver, certify,
                         order=_strategy(program).auto_order)
        if certify and o.status == "valid":
            o.certificate = {"kind": "proof", "derivation": derivation.kind2(
                n_users, kind2_method(o.result), o.solver, False, LEMMAS)}
        if o.status == "invalid" and o.result.counterexample:
            o.method = o.method or kind2_method(o.result)
            o = _with_kind2_trace(o, o.result.counterexample,
                                  Checks(program, n_users, mode, expand), program, certify,
                                  _strategy(program).free)
        return o

    def side(users: int, ghost: bool, goal: Optional[int], cut: Optional[Cutoff],
             **flags) -> _Side:
        s = _Side(users, ghost, goal, **flags)
        s.prop = prop
        s.make_gen = lambda lane=None: _rounds(program, prop, s, cut, context, start, deadline,
                                               mode, expand, extra_args, solver, certify,
                                               invgen,
                                               user_invariants, lane, kind2_invariants)
        s.gen = s.make_gen()
        # the lanes of the side, split off in this order: Kind 2, the proofs, the fuzzer; the
        # completion only on nonlinear contracts without ghost sums
        complete = s.search and COMPLETION and is_nonlinear(program) and not ghost
        s.lanes = ([frozenset({"kind2"})] if s.kind2 else []) + [PROOF_LANE] \
            + ([frozenset({"fuzz"})] if s.search else []) \
            + ([frozenset({"extend"})] if complete else [])
        return s

    # several cores: the sides in parallel (`parallel.py`)
    coord = (parallel.Coordinator(cores, deadline, prop, context, _step, houdini_progress,
                                  resume_houdini, _failed, _merge_lanes, _Lane)
             if cores is not None and cores >= 2 else None)
    if users_mode == "exact" and n_users != ANY:
        if coord is not None:
            return coord.drive(_OneCombiner(side(n_users, False, n_users, None), coord.stop))
        return _drive_one(side(n_users, False, n_users, None))
    cut = cutoff_of(context, program, mode, expand, invgen, user_invariants)
    c = cut.of_property(prop.name)
    if users_mode == "parameterized":
        ghost = c is not None and c <= n_users
        one = side(c if ghost else n_users, ghost, n_users, cut, climb=True)
        if coord is not None:
            return coord.drive(_OneCombiner(one, coord.stop))
        return _drive_one(one)
    if n_users == ANY:
        wit = None
        # a chain of existentials over methods: its instances also with a cutoff (lending
        # Liquidation_attack_any has one, 4 or 5, and no proof with it)
        sh = chains.shape(prop)
        if (c is None or sh is not None) and users_mode == "combined":
            wit = _Side(cut.steps or 1, True, None, kind2=False, search=False, prop=prop)
            wit.gen = (_chain_rounds(program, prop, sh, context, mode, expand, invgen,
                                     user_invariants, start, deadline, wit, certify)
                       if sh is not None
                       else _witness_rounds(program, prop, context, mode, expand, invgen,
                                            user_invariants, start, deadline, wit, certify))
        cc = c if users_mode == "combined" else None
        if coord is not None:
            return coord.drive(_AnyCombiner(program, prop, cut, cc, side, deadline, wit,
                                            stop=coord.stop))
        return _drive_any(program, prop, cut, cc, side, deadline, wit)
    if c is None or c > n_users:
        return _drive_combined(None, side(n_users, False, n_users, None),
                               _why_exact(cut, prop, n_users))
    param = side(c, True, n_users, cut, kind2=False, search=False)
    exact = side(n_users, False, n_users, None, alone=lambda: param.outcome is not None)
    if coord is not None:
        return coord.drive(_CombinedCombiner(param, exact, "", stop=coord.stop))
    return _drive_combined(param, exact, "")


def kind2_target(context: dict, program: S.Program, prop: S.Property, n_users: Users,
                 users_mode: str, mode: str = DEFAULT_MODE, expand=DEFAULT_EXPAND,
                 invgen: bool = True, user_invariants: bool = True) -> Tuple[int, bool]:
    """The users and the ghost sums of the transition system on which Kind 2 runs first: n
    users, or the cutoff in parameterized mode, or 1 user for ANY."""
    if n_users == ANY:
        return 1, False
    if users_mode == "parameterized":
        return effective_users(context, program, n_users, mode, expand, invgen,
                               user_invariants, prop)[:2]
    return n_users, False


def _why_exact(cut: Cutoff, prop: S.Property, n_users: int) -> str:
    """Why a property is checked with n_users users only, without its cutoff: the cutoff is
    larger, or there is none."""
    c = cut.of_property(prop.name)
    return (f"cutoff {c} > {n_users}" if c is not None
            else "no cutoff: " + (cut.outside.get(prop.name) or cut.reason
                                  or "the property has no count"))


def _exact_scope(o: Outcome, n_users: int, why: str) -> str:
    """The scope of an outcome with n_users users only: a proof holds for them only (with
    the reason, if the cutoff was not used); a counterexample has n_users users; without a
    verdict, the reason."""
    if o.status == "valid":
        return f"only for {_n(n_users)}" + (f" ({why})" if why else "")
    if o.status == "invalid":
        return f"counterexample with {_n(n_users)}"
    return why


def _step(side: _Side) -> bool:
    """One round of a side; whether it has ended (its outcome is then set). An encoding stopped
    at the time limit of the check ends the side without a verdict."""
    try:
        next(side.gen)
        return False
    except StopIteration as e:
        side.outcome = e.value
        return True
    except EncodingTimeout as e:
        side.outcome = Outcome(side.prop, kind2.PropertyResult(side.prop.name, "unknown"),
                               [e.message])
        return True


def _decided(o: Outcome) -> bool:
    return o.status in ("valid", "invalid")


def _witness_rounds(program: S.Program, prop: S.Property, context: dict, mode: str, expand,
                    invgen: bool, user_invariants: bool, start: float,
                    deadline: Optional[float], side: Optional[_Side] = None,
                    certify: bool = False) -> Generator[None, None, Outcome]:
    """Every number of users, a property without a cutoff: its instances with candidate
    witnesses of an existential over a method (`witness.instances`; DESIGN.md, Sect. 7.8)
    that have a cutoff and need no idle user (Cor. 7.8), checked on a free state with the
    invariants of Houdini, one instance at a time (from the smallest premise set to the
    strongest; a refuted instance goes on with the next set), the budget of a check doubled
    after each pass over the instances, that of a round of the side at each round. An
    instance implies the property; a proof of an instance holds for every n >= L = max(c_H,
    its cutoff), and for every n < L since the instance needs no idle user. Without such a
    proof, unknown (a refuted instance refutes nothing).

    Disjunctive instances (`witness.Cases`; on lending_int_v2 Liquidation_defence, no single
    call is a defence, and the disjunction of setPrice(1) and setPrice(sdebt[a] * idx) was
    proved in 2 s, 2026-11-06): at the first refutation of an instance, its counterexample
    with the strongest premise set (one more run, with the budget of a check; the instance
    goes on with its other sets as before) goes to `witness.Cases`, the last refuted first,
    one after each check of an instance, once the instances with guard terms are checked;
    the disjunctive instance they give, if any, is checked next, with the strongest premise
    set only. Taken only after a first pass over all the instances, the counterexamples came
    too late on cases.sol under load (its 34 instances took 146 s over the rounds of the
    side); with the weakest premise sets, 55 of the 512 calls of the pool held at the states
    of lending_int_v2, and the same cases came again for 8 states."""
    unknown = Outcome(prop, kind2.PropertyResult(prop.name, "unknown"), [])
    found = witness.instances(program, prop)
    # without an existential over a method: the instances of a block of existentials over
    # numbers (`numwit.py`), found from states of the fuzzer once Houdini is done
    numeric = not found and numwit.site(prop.formula) is not None
    cut = cutoff_of(context, program, mode, expand, invgen, user_invariants)
    if not (found or numeric) or cut.steps is None:
        return unknown
    checks = context[("cutoff checks", id(program), invgen, user_invariants)]
    scanner = Scanner(System.make(program, 1))

    def downward(inst: S.Property) -> bool:
        try:
            return scanner.idle_needed(inst.formula) == 0
        except OutOfFragment:
            return False

    def usable(found):
        """The instances with a cutoff that need no idle user (Cor. 7.8)."""
        if not found:
            return []
        icut = checks.cutoff([inst for _, inst in found])
        return [(text, inst) for text, inst in found
                if icut.of_property(inst.name) is not None and downward(inst)]

    found = usable(found)
    if not (found or numeric):
        return unknown
    invs = _entry(context, program, cut.steps, mode, expand, invgen, user_invariants, True)
    budget = FIRST_BUDGET
    publish = side.publish if side is not None else None
    while invs.proved is None:          # Houdini (also run by the side with the cutoff)
        left = None if deadline is None else deadline - time.time()
        if left is not None and left <= 1:
            return unknown
        _houdini_pass(invs, budget if left is None else min(budget, left), publish)
        budget *= 2
        yield
    if numeric:
        try:
            found = usable(numwit.instances(program, prop, invs.fuzzer_for(max(2, invs.users))))
        except (OutOfFragment, KindHMLError, NotImplementedError, ValueError, TypeError,
                KeyError, IndexError, RecursionError):
            found = []
        if not found:
            return unknown
    # each instance: its premise sets (from the smallest) and the index of the current one;
    # one Kind 2 run per check (with the 64 instances of Liquidation_defence_exists in one
    # run, none was decided in 300 s; alone, each is decided in 0.5 s)
    pending = [(text, inst, premises, 0) for text, inst in found
               for premises in [invs.checks.premises(inst, invs.assumed())] if premises]
    # the instances with guard terms, checked first: the counterexamples are taken after
    # them (a guard often names the amount of a strategy, Sect. 7.8: the 12 rows proved by an
    # instance in the run of 2026-11-06 were all proved by one with a guard term; taking
    # counterexamples from the start made lending_real Liquidation_defence 16 s -> 61 s)
    guarded = {text for text, _ in witness.choices(program, prop, guarded=True)}
    first = sum(1 for text, _, _, _ in pending if text in guarded)
    cases = witness.Cases(program, prop)
    cases.given |= {frozenset([text]) for text, _ in found}
    # the instances refuted, at their first refutation: (description, instance, its
    # strongest premise set, the refuted case), whose counterexamples go to `cases`
    refuted: List[Tuple[str, S.Property, object, str]] = []
    made = 0                            # the disjunctive instances made

    def disjunctive(b: float):
        """The counterexample of the last refuted instance, and the instance of `cases`
        with it (an entry of `pending`), or None. The last first: a disjunctive instance
        is refuted at a state where its cases fail, which changes the next cases; the
        states of the earlier instances mostly agree with them (cases.sol: 13 states in a
        row gave the same cases, 2026-11-06)."""
        nonlocal made
        text, inst, prem, case = refuted.pop()
        try:
            u = max(1, invs.checks.property_count(prem, inst))
            checks_u = invs.checks_for(u)
            lus, names = checks_u.property_check(inst, prem)
            status, res, _, _ = _free_run_cex(lus, case if case in names else names[0], b,
                                              _strategy(program).free)
            if status == "valid" and len(names) == 1:
                return text, inst, [prem], 0        # its check proves the property
            if status != "invalid" or res is None or not res.counterexample:
                return None
            values = state_values(res.counterexample)
            st = state_from_values({p: python_constant(v) for p, v in values.items()},
                                   checks_u.enc.system, checks_u.enc)
            chosen = cases.add(st, checks_u.enc.system)
            if not any(cases.states - 1 in h for h in cases.holds):
                # no call of the pool holds there: a target for the fuzzers of the exact
                # sides, as a counterexample to induction (those of properties with an
                # existential over a method have none)
                known: set = set()
                st_known = state_from_values({p: python_constant(v) for p, v in values.items()},
                                             checks_u.enc.system, checks_u.enc, known=known)
                have = locations(st_known)
                model = _stream_inputs(res.counterexample)
                fact = {"target_users": u, "inputs": _input_values(model),
                        "guide": {loc: have[loc] for loc in known if loc in have} or None,
                        "cti": describe_state(values) + _inputs(model), "direct": False,
                        "witness": True}
                if fact["guide"]:
                    if side is not None and side.publish is not None:
                        side.publish(fact)
                    else:
                        context.setdefault(("witness targets", prop.name), []).append(fact)
            if chosen is None:
                return None
            made += 1
            text, new = witness.instance(prop, chosen, f"{prop.name}__d{made}")
            if checks.cutoff([new]).of_property(new.name) is None or not downward(new):
                return None
            # the strongest premise set only (as `_chain_rounds`): its counterexample is
            # the next state of `cases`; with the smallest first, a refuted instance waited
            # for the next pass to be refuted with the strongest
            premises = invs.checks.premises(new, invs.assumed())[-1:]
            return (text, new, premises, 0) if premises else None
        except EncodingTimeout:
            raise                           # the time limit: `_step` gives unknown
        except (OutOfFragment, KindHMLError, NotImplementedError, ValueError, TypeError,
                KeyError, IndexError, RecursionError):
            return None

    per = FIRST_BUDGET / 2              # the budget of a check, doubled after each pass
    budget, k = FIRST_BUDGET, 0         # the budget of a round; the next instance
    cti_next = False                    # whether a counterexample is taken next
    while pending or refuted:
        end = time.time() + budget
        while (pending or refuted) and time.time() < end:
            left = None if deadline is None else deadline - time.time()
            if left is not None and left <= 1:
                return unknown
            if refuted and (not pending or (first <= 0 and cti_next)):
                cti_next = False
                new = disjunctive(per if left is None else min(per, left))
                if new is not None:
                    pending.insert(k, new)  # checked next
                continue
            text, inst, premises, i = pending[k]
            case = None
            try:
                u = max(1, invs.checks.property_count(premises[i], inst))
            except OutOfFragment:
                status = "invalid"      # not checked: the next premise set, if any
            else:
                lus, names = invs.checks_for(u).property_check(inst, premises[i])
                status, case, solver = _free_run(lus, names, per if left is None
                                                 else min(per, left), _strategy(program).free)
            if status == "valid":
                low = max(invs.users, u)
                o = _valid(prop, "invariants", time.time() - start, solver)
                o.scope = (f"n >= {low} by invariants"
                           + (f", n < {low} by the proof with {_n(low)}, which holds for"
                              " fewer users" if low > 1 else "")
                           + f"; for the instance {text} of {prop.name}")
                if certify:
                    o.certificate = _instance_proof(invs, user_invariants, text, inst, u,
                                                    premises[i], False, solver)
                return o
            if status == "invalid":
                if case is not None and i == 0:
                    refuted.append((text, inst, premises[-1], case))
                if i + 1 < len(premises):
                    pending[k] = (text, inst, premises, i + 1)
                else:
                    del pending[k]
                    k -= 1
            k += 1
            if k >= len(pending):
                k, per = 0, per * 2
            cti_next = True             # a counterexample, then an instance, in turn
            first -= 1
        yield
        budget *= 2
    return unknown


def _chain_rounds(program: S.Program, prop: S.Property, sh: chains.Shape, context: dict,
                  mode: str, expand, invgen: bool, user_invariants: bool, start: float,
                  deadline: Optional[float], side: Optional[_Side] = None,
                  certify: bool = False) -> Generator[None, None, Outcome]:
    """Every number of users, a chain of existentials over methods (`chains.py`; DESIGN.md,
    Sect. 7.9): instances in the order of `chains.Search`, each checked on a free state with the
    invariants of Houdini (the strongest premise set; z3 directly, else Kind 2), with the
    budget of the round, which doubles at each round; a counterexample is a new state of the
    search. The first check is that of the property weakened to `premise -> false`
    (`fuzz.weakened`): its counterexample is the first state; its proof proves the property,
    which it implies. As for `_witness_rounds`, a proved instance that has a cutoff and needs
    no idle user proves the property for every n."""
    unknown = Outcome(prop, kind2.PropertyResult(prop.name, "unknown"), [])
    cut = cutoff_of(context, program, mode, expand, invgen, user_invariants)
    if cut.steps is None:
        return unknown
    cchecks = context[("cutoff checks", id(program), invgen, user_invariants)]
    scanner = Scanner(System.make(program, 1))
    invs = _entry(context, program, cut.steps, mode, expand, invgen, user_invariants, True)
    budget = FIRST_BUDGET
    publish = side.publish if side is not None else None
    while invs.proved is None:          # Houdini (also run by the side with the cutoff)
        left = None if deadline is None else deadline - time.time()
        if left is not None and left <= 1:
            return unknown
        _houdini_pass(invs, budget if left is None else min(budget, left), publish)
        budget *= 2
        yield
    search = chains.Search(program, prop, sh)
    cache: Dict[tuple, Optional[_DirectCases]] = {}
    checked: dict = {}                  # the premises of the last check, and how it was done

    def check(inst: S.Property, b: float):
        """(status, solver, users of the check, a state where the instance is false or None,
        its system). "outside": no cutoff, idle users needed, or an error of the encoding or
        of the solvers: the instance is not checked again."""
        try:
            if cchecks.cutoff([inst]).of_property(inst.name) is None \
                    or scanner.idle_needed(inst.formula) != 0:
                return "outside", "", None, None, None
            premises = invs.checks.premises(inst, invs.assumed())[-1]
            u = max(1, invs.checks.property_count(premises, inst))
            checks = invs.checks_for(u)
            status, _, solver, answer = _direct_check(checks, inst, premises, [], b, cache,
                                                      (inst.name,))
            values = None
            checked.update(premises=premises, direct=status != "inapplicable")
            if status == "inapplicable":
                lus, names = checks.property_check(inst, premises)
                status, res, solver, _ = _free_run_cex(lus, names[0], b,
                                                       _strategy(program).free)
                if status == "invalid" and res is not None and res.counterexample:
                    values = state_values(res.counterexample)
            elif status == "invalid" and answer is not None:
                values = {p: direct.literal(v) for p, v in answer.values.items()
                          if p.startswith("s.")}
            st = (state_from_values({p: python_constant(v) for p, v in values.items()},
                                    checks.enc.system, checks.enc) if values else None)
            return status, solver, u, st, checks.enc.system
        except EncodingTimeout:
            raise                           # the time limit: `_step` gives unknown
        except (OutOfFragment, KindHMLError, NotImplementedError, ValueError, TypeError,
                KeyError, IndexError, RecursionError):
            return "outside", "", None, None, None

    weak = S.Property(prop.name + "__premise", fuzz_weakened(prop.formula), None, prop.pos)
    weak_open = True                    # the weakened property: checked once per round
    undecided: List[Tuple[str, S.Property]] = []    # instances checked again, with more time
    expanded: set = set()               # the instances whose partial instances were added
    exhausted = False
    budget, first = FIRST_BUDGET, True
    while weak_open or undecided or not exhausted:
        # the first round gets CHAIN_FIRST_ROUND: the model of the premise, the scores at two
        # states and two or three instances; with the budget of 4 s, then 8 s, the proofs of the
        # 4 true Liquidation_attack_any rows came 3 rounds later, 330-420 s after the invariants
        # (the rounds of the other sides take 60-100 s there), at the first or second instance
        end = time.time() + (max(budget, CHAIN_FIRST_ROUND) if first else budget)
        first = False
        queue = ([(None, weak)] if weak_open else []) + undecided
        undecided = []
        while time.time() < end:
            if queue:
                text, inst = queue.pop(0)
            else:
                nxt = None if exhausted else search.next()
                if nxt is None:
                    exhausted = True
                    break
                text, inst = nxt
            left = None if deadline is None else deadline - time.time()
            if left is not None and left <= 1:
                return unknown
            status, solver, u, st, system = check(inst, budget if left is None
                                                  else min(budget, left))
            if status == "valid":
                low = max(invs.users, u)
                o = _valid(prop, "invariants", time.time() - start, solver)
                o.scope = (f"n >= {low} by invariants"
                           + (f", n < {low} by the proof with {_n(low)}, which holds for"
                              " fewer users" if low > 1 else "")
                           + ("; its premise never holds" if inst is weak
                              else f"; for the instance {text} of {prop.name}"))
                if certify:
                    o.certificate = _instance_proof(
                        invs, user_invariants, "its premise never holds" if inst is weak
                        else text, inst, u, checked["premises"], checked["direct"], solver)
                return o
            if inst is weak:
                weak_open = status == "unknown"
            elif status == "unknown":
                undecided.append((text, inst))
                if inst.name not in expanded:
                    # its partial instances (`numwit.partial_instances`), checked from the
                    # next round on: on lending-amm (real) Liquidation_attack_any, z3 needs the
                    # amount of the first call fixed (2026-12-13; found on these rows)
                    expanded.add(inst.name)
                    try:
                        parts = numwit.partial_instances(program, inst)
                    except (KindHMLError, NotImplementedError, ValueError, TypeError,
                            KeyError, IndexError, RecursionError):
                        parts = []
                    undecided += [(f"{text}, {ptext}", p) for ptext, p in parts]
                    expanded.update(p.name for _, p in parts)
            if st is not None:
                try:
                    search.add(st, system)
                except (Revert, KeyError, ZeroDivisionError, TypeError, ValueError,
                        NotImplementedError, IndexError, RecursionError):
                    pass                    # a state the interpreter cannot run: not scored
        undecided = [x for x in queue if x[1] is not weak] + undecided
        yield
        budget *= 2
    return unknown


def _instance_proof(invs: "_Invariants", user_invariants: bool, text: str, inst: S.Property,
                    u: int, premises: List[str], by_z3: bool, solver: str) -> dict:
    """With --certificate: the proof of the property by an instance proved on a free state of u
    users (`_witness_rounds`, `_chain_rounds`), for every number of users: rule W over A over
    F, A covering the numbers below its cutoff by Cor. 7.8 (the instance needs no idle
    user)."""
    f = derivation.free(derivation.houdini(invs, user_invariants), u, premises, by_z3, False,
                        by_z3, solver)
    return {"kind": "proof",
            "derivation": derivation.instance(text, inst.formula, derivation.every([f]))}


def _failed(prop: S.Property, status: str, message: str) -> Outcome:
    """The outcome of a side that failed ("error") or was stopped ("unknown") in a worker
    (`parallel.py`)."""
    return Outcome(prop, None if status == "error" else kind2.PropertyResult(prop.name, status),
                   [message])


def _merge_lanes(outs: Dict[FrozenSet[str], Outcome]) -> Outcome:
    """The outcome of a side whose lanes (`parallel.py`) all ended without a verdict: that of
    its Kind 2 lane, if any (with the numbers of users it proved, `true_for`), else that of its
    proofs, else any; with the counterexample to induction of the proofs, the memory kills of
    all, and the errors of the lanes that failed."""
    def of(task: str) -> Optional[Outcome]:
        return next((o for g, o in outs.items() if task in g), None)
    o = replace(of("kind2") or of("proof") or next(iter(outs.values())))
    proofs = of("proof")
    o.cti = o.cti or (proofs.cti if proofs else "") or next((x.cti for x in outs.values()
                                                            if x.cti), "")
    o.memory_killed = any(x.memory_killed for x in outs.values())
    o.errors = list(dict.fromkeys(list(o.errors) + [e for x in outs.values()
                                                     if x.status == "error"
                                                     for e in x.errors]))
    return o


def _drive_one(side: _Side) -> Outcome:
    while not _step(side):
        pass
    return side.outcome


class _OneCombiner:
    """One side (exact or parameterized mode), for the parallel driver, which may split it
    into lanes (`parallel.py`): its outcome is the outcome, as with `_drive_one`."""

    def __init__(self, side: _Side, stop: Callable[[_Side], None]):
        self.side, self.stop, self.sides = side, stop, [side]

    def live(self) -> List[_Side]:
        return [s for s in self.sides if s.outcome is None]

    def done(self) -> bool:
        return not self.live()

    def close(self) -> None:
        for s in self.live():
            self.stop(s)

    def ended(self, s: _Side) -> Optional[Outcome]:
        return s.outcome if _decided(s.outcome) else None

    def final(self) -> Outcome:
        return self.side.outcome


class _CombinedCombiner:
    """Combined mode, n users: the parameterized side (if the property has a cutoff at most n)
    and the exact side, until a verdict for n users. The parameterized side only proves
    (Houdini and the check on a free state): it ends when that check is refuted, and the
    exact side, which searches for counterexamples with n users, then runs alone. A proof of
    the parameterized side holds for n (Prop. 7.9); without a verdict, the outcome of the
    exact side. Shared by the serial driver (`_drive_combined`) and the parallel one
    (`parallel.py`); `stop(side)` stops a side (serial: closes its generator)."""

    def __init__(self, param: Optional[_Side], exact: _Side, why: str,
                 stop: Callable[[_Side], None]):
        self.param, self.exact, self.why, self.stop = param, exact, why, stop
        self.sides = [s for s in (param, exact) if s is not None]

    def live(self) -> List[_Side]:
        return [s for s in self.sides if s.outcome is None]

    def done(self) -> bool:
        return not self.live()

    def close(self) -> None:
        for s in self.live():
            self.stop(s)

    def ended(self, s: _Side) -> Optional[Outcome]:
        """The verdict, if the side `s`, which has just ended, gives one."""
        if not _decided(s.outcome):
            return None
        if s is self.exact:
            s.outcome.scope = _exact_scope(s.outcome, self.exact.users, self.why)
        elif s.outcome.status == "valid" and _proof_of(s.outcome) is not None:
            # with --certificate: a proof from L <= n on holds for n (rule C)
            s.outcome.certificate = {"kind": "proof", "derivation": derivation.combined(
                self.exact.users, _proof_of(s.outcome))}
        return s.outcome

    def final(self) -> Outcome:
        """The outcome without a verdict, once every side has ended."""
        o = self.exact.outcome
        o.scope = self.why
        if self.param is not None:
            o.scope = (f"no verdict with {_n(self.exact.users)}, nor with the cutoff"
                       f" {self.param.users}")
            o.cti = o.cti or self.param.outcome.cti
        return o


def _proof_of(o: Optional[Outcome]) -> Optional[dict]:
    """The derivation of the proof certificate of `o`, if any (--certificate)."""
    c = o.certificate if o is not None else None
    return c["derivation"] if c is not None and c.get("kind") == "proof" else None


def _drive_combined(param: Optional[_Side], exact: _Side, why: str) -> Outcome:
    """Combined mode, n users (`_CombinedCombiner`), in this process: one round of each side
    in turn."""
    comb = _CombinedCombiner(param, exact, why, stop=lambda s: s.gen.close())
    while not comb.done():
        for s in comb.sides:
            if s.outcome is None and _step(s):
                v = comb.ended(s)
                if v is not None:
                    comb.close()
                    return v
    return comb.final()


class _AnyCombiner:
    """Every number of users n >= 1 (DESIGN.md, Sect. 7.6). The sides: with a cutoff c, the
    parameterized side P (its proofs hold for every n >= L, with L <= c) and the exact sides
    for m = 1, ..., c - 1; without a cutoff, the exact side for 1 user. While P has not proved
    the property, when all the exact sides have ended before the deadline, the exact side
    with one more user starts (best effort, for counterexamples with more users;
    `next_side`). A counterexample with any m users refutes the property. The property is
    valid if P proves it for every n >= L and each m < L is proved: by the exact side with m
    users, or, if no address variable is universal in the negation of the property, by any
    proof with M >= m users, P's included (Cor. 7.8). After P's proof, the exact sides with
    m >= L stop. The side `wit`, if any, proves instances of an existential over a method
    (`_witness_rounds`): its proof holds for every n. Shared by the serial driver
    (`_drive_any`) and the parallel one (`parallel.py`); `stop(side)` stops a side (serial:
    closes its generator)."""

    def __init__(self, program: S.Program, prop: S.Property, cut: Cutoff, c: Optional[int],
                 side: Callable[..., _Side], deadline: Optional[float], wit: Optional[_Side],
                 stop: Callable[[_Side], None]):
        self.prop, self.c, self.side, self.deadline, self.wit, self.stop = \
            prop, c, side, deadline, wit, stop
        self.sides: List[_Side] = []
        self.exact: Dict[int, _Side] = {}
        # the numbers of users m proved, each with the users M of its proof: M = m, or M > m
        # by Cor. 7.8 (for m >= L, covered by the proof of P, M = m)
        self.proved: Dict[int, int] = {}
        # with --certificate: the derivations of those proofs, by M
        self.derivations: Dict[int, dict] = {}
        try:
            self.downward = Scanner(System.make(program, 1)).idle_needed(prop.formula) == 0
        except OutOfFragment:
            self.downward = False
        self.param = (side(c, True, None, cut, kind2=False, alone=self.alone)
                      if c is not None else None)
        if self.param is not None:
            self.sides.append(self.param)
        if wit is not None:
            self.sides.append(wit)
        for m in range(1, c if c is not None else 2):
            self.add(m)
        self.low: Optional[int] = None  # P proved every n >= low

    def alone(self) -> bool:
        return sum(1 for s in self.sides if s.outcome is None) == 1

    def add(self, m: int) -> _Side:
        self.exact[m] = self.side(m, False, None, None, alone=self.alone)
        self.sides.append(self.exact[m])
        return self.exact[m]

    def live(self) -> List[_Side]:
        return [s for s in self.sides if s.outcome is None]

    def done(self) -> bool:
        return not self.live()

    def close(self) -> None:
        for s in self.live():
            self.stop(s)

    def cover(self, ms, users: Optional[int], o: Outcome) -> None:
        """The numbers of users ms are proved by `o`, a proof with `users` users (None: each
        with its own number); their exact sides stop."""
        for m in ms:
            self.proved.setdefault(m, m if users is None else users)
            if _proof_of(o) is not None:
                self.derivations.setdefault(m if users is None else users, _proof_of(o))
            if self.exact.get(m) is not None and self.exact[m].outcome is None:
                self.stop(self.exact[m])
                self.exact[m].outcome = o

    def ended(self, s: _Side) -> Optional[Outcome]:
        """The verdict, if the side `s`, which has just ended, gives one (with the proofs
        before it); the sides it covers are stopped."""
        o = s.outcome
        if o.status == "invalid":
            if s is not self.param:
                o.scope = f"counterexample with {_n(o.users or s.users)}"
            return o
        if o.status != "valid":
            return None
        if s is self.wit:
            return o
        if s is self.param:
            # P runs without Kind 2: its proofs, by invariants, hold from users_from on
            assert o.users_from is not None, o.describe()
            self.low = o.users_from
            self.cover([m for m in self.exact if m >= self.low], None, o)
            if self.downward:
                self.cover(range(1, self.low), self.low, o)
        else:
            self.cover(range(1, s.users + 1) if self.downward else [s.users], s.users, o)
        low, proved = self.low, self.proved
        if low is not None and all(m in proved for m in range(1, low)):
            v = self.param.outcome
            if _proof_of(v) is not None:
                # with --certificate: P's proof and those of the m < low (rule A)
                below = [_proof_of(v)]
                for big in sorted({proved[m] for m in range(1, low)}):
                    d = self.derivations.get(big)
                    if d is None:
                        below = []
                        break
                    if all(d is not x for x in below):
                        below.append(d)
                v.certificate = ({"kind": "proof", "derivation": derivation.every(below)}
                                 if below else
                                 {"kind": "none", "note": "a proof for fewer users has no"
                                                          " certificate"})
            v.scope = f"n >= {low} by invariants"
            more = sorted({proved[m] for m in range(1, low) if proved[m] != m})
            own = [m for m in range(1, low) if proved[m] == m and m not in more]
            if not more:
                v.scope += f", n < {low} one by one" if low > 1 else ""
            else:
                v.scope += (f", n < {low} by " + (f"{_proofs(own)}, and by " if own else "")
                            + _proofs(more) + (", which holds" if len(more) == 1
                                               else ", which hold") + " for fewer users")
            return v
        return None

    def next_side(self) -> Optional[_Side]:
        """The exact side with one more user, if one is due (P has not proved the property,
        every exact side has ended, the deadline has not passed): it is made and returned."""
        if (self.low is None and all(s.outcome is not None for s in self.exact.values())
                and (self.deadline is None or time.time() < self.deadline)):
            return self.add(max(self.exact, default=(self.c or 1) - 1) + 1)
        return None

    def spare_side(self) -> Optional[_Side]:
        """With a free CPU (`parallel.py`): the exact side with one more user than the
        largest, before the others have ended, while P has not proved the property and the
        deadline has not passed; one at a time (none while the last one made so is live)."""
        if self.low is not None or (self.deadline is not None
                                    and time.time() >= self.deadline):
            return None
        if getattr(self, "spare", None) is not None and self.spare.outcome is None:
            return None
        self.spare = self.add(max(self.exact, default=(self.c or 1) - 1) + 1)
        return self.spare

    def final(self) -> Outcome:
        """The outcome without a verdict, once every side has ended."""
        prop, c, low, proved, exact = self.prop, self.c, self.low, self.proved, self.exact
        k = 0
        while k + 1 in proved:
            k += 1
        others = [m for m in sorted(proved) if m > k and (low is None or m < low)]
        parts = (([f"up to {_n(k)}"] if k else [])
                 + ([f"for {_users_list(others)}"] if others else [])
                 + ([f"for every n >= {_n(low)}"] if low else []))
        # an error (of Kind 2) of a side still needed is the outcome, as with n users; not one
        # of a side covered by another proof, or of a side from the cutoff on (best effort)
        bound = low or c
        failed = [s.outcome for m, s in exact.items() if s.outcome.status == "error"
                  and m not in proved and (bound is None or m < bound)]
        errors = list(dict.fromkeys(e for f in failed for e in f.errors))
        o = Outcome(prop, None if failed else kind2.PropertyResult(prop.name, "unknown"),
                    errors, true_for=" and ".join(parts))
        o.cti = next((s.outcome.cti for s in self.sides if s.outcome.cti), "")
        unproved = [m for m in sorted(exact) if m not in proved]
        open_ = ([f"with {_users_list(unproved)}"] if unproved else []) + \
            ([f"with the cutoff {c}"] if self.param is not None and low is None else [])
        o.scope = "; ".join(([f"true {o.true_for}"] if o.true_for else [])
                            + ([f"no verdict {', nor '.join(open_)}"] if open_ else []))
        return o


def _drive_any(program: S.Program, prop: S.Property, cut: Cutoff, c: Optional[int],
               side: Callable[..., _Side], deadline: Optional[float],
               wit: Optional[_Side] = None) -> Outcome:
    """Every number of users n >= 1 (`_AnyCombiner`), in this process: one round of each live
    side in turn."""
    comb = _AnyCombiner(program, prop, cut, c, side, deadline, wit,
                        stop=lambda s: s.gen.close())
    while True:
        for s in comb.live():
            if s.outcome is not None or not _step(s):
                continue
            v = comb.ended(s)
            if v is not None:
                comb.close()
                return v
        if comb.next_side() is None and comb.done():
            break
    return comb.final()


def _proofs(ms: List[int]) -> str:
    """"the proof with 1 user", "the proofs with 1, 3 users"."""
    return f"the proof{'' if len(ms) == 1 else 's'} with {_users_list(ms)}"


def _users_list(ms: List[int]) -> str:
    """The numbers of users ms (increasing, not empty) as ranges: "1-3, 5 users"."""
    runs: List[List[int]] = []
    for m in ms:
        if runs and m == runs[-1][-1] + 1:
            runs[-1].append(m)
        else:
            runs.append([m])
    text = ", ".join(str(r[0]) if len(r) == 1 else f"{r[0]}-{r[-1]}" for r in runs)
    return f"{text} user" if ms == [1] else f"{text} users"


def _rounds(program: S.Program, prop: S.Property, side: _Side, cut: Optional[Cutoff],
            context: dict, start: float, deadline: Optional[float], mode: str, expand,
            extra_args: Optional[List[str]], solver: str, certify: bool, invgen: bool,
            user_invariants: bool, lane: Optional[_Lane] = None,
            kind2_invariants: str = "none") -> Generator[None, None, Outcome]:
    """The check of a property with the users of `side`, in rounds: a generator that yields
    after each round and returns the outcome.

    Rounds of the following tasks, one Kind 2 job at a time,
    each with the round's budget (FIRST_BUDGET, doubled at each round; task 5 gets
    KIND2_SHARE budgets, or, with a time limit and linear arithmetic, all the time left):
      1. prove the invariants (`invariants.py`; shared by the properties of a run through
         `context`): those of the file (unless `user_invariants` is false) and, with
         `invgen`, the generated candidates (`invgen.py`);
      2. "invariants": check the property on a free state satisfying them (with ghost sums,
         then also with the witness premises of its sums, `Checks.witness_axioms`, if their
         users fit in N); a counterexample s* of the checks without them ends those checks
         and starts task 3;
      3. "reach": BMC search for s* in the transition system (a counterexample of the property);
      4. "fuzz": random testing, guided by s* if any, then unguided, confirmed exactly
         (`fuzz.py`); then, as a task of its own with 1 budget, "extend": on nonlinear
         contracts, states of the fuzzer completed by one transaction found by the solver
         (`extend.py`), confirmed exactly;
      5. "kind2": `kind2_search`, with BMC and k-induction only after the memory limit
         killed a solver. With `kind2_invariants` "assert" or "property", once Houdini has
         ended (in this process, or in the proof lane, which then stops the run of a lane of
         Kind 2), its program has the invariants proved (`lustre_for`), if they hold with its
         number of users; until then, Kind 2 does not get all the time left.
    An invariant proved inductive (task 1) is valid ("inductive"). Task 5 runs only if
    `side.kind2`; it gets all the time left only if `side.alone()`.

    With ghost sums (parameterized mode; DESIGN.md, Sect. 7), the side has N = max(c_H, c_R)
    users, the cutoff of the property (`effective_users`), and each task uses its own
    number of users: each step of Houdini its cutoff (the invariants then hold for every
    n >= c_H, the largest of them, `_Invariants.users`); the check of the property on a free
    state the cutoff u of its premises (the property then holds for every n >= max(c_H, u));
    the searches for counterexamples and Kind 2, N users. A counterexample holds for every
    n >= its number of users if the property has no address variable universal in its
    negation (`Scanner.dual`; the other users stay idle), or if its final state has enough
    idle users (Lemma 7.6, `Scanner.idle_needed`, `idle_users`); otherwise it says nothing
    about the `side.goal` users, and the outcome is unknown (with goal None, every n >= 1,
    any counterexample is a verdict). A proof of task 5 holds for its number of users m, and
    for every n <= m if the property has no such variable (Cor. 7.8). With `side.climb`, if
    m < goal, Kind 2 goes on with m + 1 users, up to goal, and the outcome is unknown, true
    for the numbers of users proved, until a verdict for goal; the other searches for
    counterexamples stop, since none found would extend to goal, and the check stops when
    only Kind 2 is left and it stops."""
    users, ghost, goal = side.users, side.ghost, side.goal
    # parameterized mode: the idle users a counterexample needs to extend to more users
    need = Scanner(System.make(program, users)).idle_needed(prop.formula) if ghost else 0
    dual = need > 0
    # the added users have the balance of the idle ones; 0 if a sum of the balances matters
    balance_sum = BALANCE in summed_maps(S.Program(program.contracts, (prop,),
                                                   program.balance_type))

    # whether a transaction can read the balance of a user that takes no part in it
    code_sums_balance = BALANCE in summed_maps(S.Program(program.contracts, (),
                                                         program.balance_type))

    def idle_group(final: Optional[Dict[str, object]], m: int) -> Tuple[object, List[str]]:
        """The largest group of users idle for the same balance b in the final state of a
        counterexample with m users (Lemma 7.6; b = 0 if a sum of the balances matters): (b,
        the users)."""
        if final is None:
            return 0, []
        groups = idle_users(final, System.make(program, m))
        return max(((b, list(us)) for b, us in groups.items() if b == 0 or not balance_sum),
                   key=lambda g: len(g[1]), default=(0, []))

    def idle(final: Optional[Dict[str, object]], m: int) -> int:
        """The largest number of idle users with the same balance (`idle_group`)."""
        return len(idle_group(final, m)[1])

    def normalized(final: Optional[Dict[str, object]], participants: Optional[set],
                   m: int) -> Optional[Tuple[Dict[str, object], set]]:
        """The final state of the same counterexample in which the users that take no part
        in its transactions (not a sender, a called address or an argument; the address
        fields only hold such users) have initial balance 0: no transaction reads or
        changes their balances (unless the contracts sum the balances), so it is the final
        state with their balances set to 0; returned with these users. None if the property is
        not false there (exact check), or nothing changes."""
        if final is None or participants is None or code_sums_balance:
            return None
        system = System.make(program, m)
        zero = 0 if program.balance_type != S.REAL else Fraction(0)
        moved = {u for u in system.users if u not in participants
                 and final.get(f"s.balance.k_{u}") != zero}
        if not moved:
            return None
        out = dict(final)
        out.update({f"s.balance.k_{u}": zero for u in moved})
        checks = invs.checks_for(m)
        literal = state_literal(state_from_values(out, system, checks.enc), system, checks.enc)
        return (out, moved) if exact(checks, literal, CONFIRM_SECONDS)[0] == "invalid" else None

    def extends(final: Optional[Dict[str, object]], participants: Optional[set],
                m: int) -> Optional[Tuple[str, dict]]:
        """Why a counterexample with m users holds for every n >= m (Lemmas 7.5 and 7.6),
        or None: the text of the scope, and the extension of its certificate (CERTIFICATES.md,
        Def. 3.1, item 7; "zeroed": the users whose initial balance is set to 0)."""
        if not dual:
            return "", {"lemma": "7.5"}
        b, us = idle_group(final, m)
        if len(us) >= need:
            return (f" ({len(us)} idle users, {need} needed)",
                    {"lemma": "7.6", "need": need, "balance": certificate.value_json(b),
                     "idle": sorted(us)})
        found = normalized(final, participants, m)
        if found is not None:
            moved, zeroed = found
            b, us = idle_group(moved, m)
            if len(us) >= need:
                return (f" ({len(us)} idle users, with initial balance 0, {need} needed)",
                        {"lemma": "7.6", "need": need, "balance": certificate.value_json(b),
                         "idle": sorted(us), "zeroed": sorted(zeroed)})
        return None

    def proved_for(m: int) -> str:
        """The numbers of users for which the proofs by Kind 2 with users, ..., m users hold:
        every n <= m if the property has no address variable universal in its negation (Cor.
        7.8)."""
        if not dual:
            return f"up to {_n(m)}"
        return f"for {_n(m)}" if m == users else f"for {users} to {_n(m)}"

    notes: List[str] = []           # counterexamples that do not extend

    def scoped(o: Outcome, low: int, checked: Optional[int] = None,
               final: Optional[Dict[str, object]] = None,
               participants: Optional[set] = None) -> Outcome:
        """The outcome with the numbers of users for which it holds (parameterized mode):
        a proof by tasks 1-2 for every n >= low; a counterexample with low users, whose
        final state is `final` (by path) and whose transactions name `participants`."""
        if cut is None:
            return o
        if not ghost:
            o.scope = _exact_scope(o, users, _why_exact(cut, prop, users))
            return o
        if o.status == "valid":
            if o.method in ("inductive", "invariants"):
                o.scope, o.users_from = f"for every n >= {_n(low)}", low
            else:
                o.scope = proved_for(low)
            if checked is not None and checked != low:
                o.scope += f"; property checked with {_n(checked)}"
        elif o.status == "invalid" and (ext := extends(final, participants, low)) is not None:
            why, data = ext
            o.scope = f"counterexample with {_n(low)}, for every n >= {low}{why}"
            o.users_from = low
            zeroed = data.get("zeroed", [])
            zero = certificate.value_json(Fraction(0) if program.balance_type == S.REAL else 0)
            if o.initial and zeroed:
                # the trace that the lemma extends: the users outside it have balance 0
                o.initial = {"balance": {a: (zero if a in zeroed else v)
                                         for a, v in o.initial["balance"].items()},
                             "block": o.initial["block"]}
            if o.certificate is not None and o.certificate.get("kind") == "counterexample":
                o.certificate["extension"] = data
                if zeroed:
                    system = invs.checks_for(low).enc.system
                    certificate.zero_balances(o.certificate, zeroed, system)
                    o.certificate["refutation"] = _refutation(
                        program, invs.checks_for(low), prop,
                        certificate.state_of(o.certificate["final"], system), CERTIFY_SECONDS,
                        solvers_=free_solvers)
        elif o.status == "invalid" and goal is None:
            o.scope = f"counterexample with {_n(low)}"      # every n >= 1: a verdict
        elif o.status == "invalid" and low < goal:
            notes.append(f"a counterexample with {_n(low)} does not extend to {_n(goal)}:"
                         f" {idle(final, low)} idle users, {need} needed")
            o = Outcome(prop, kind2.PropertyResult(prop.name, "unknown"), o.errors, o.solver,
                        o.method, o.cti, trace=o.trace, scope=notes[-1])
        elif o.status == "invalid":
            o.scope = f"counterexample with {_n(low)}"      # low == goal: a verdict for goal
        else:
            # an outcome true for fewer users (Kind 2): what the run with more users gave
            head = (([k2_note] if k2_note else []) if o.true_for
                    else [f"no verdict with the cutoff {low}"])
            o.scope = "; ".join(head + notes[-1:])
        return o

    def proof(o: Outcome, node: Callable[[], dict]) -> Outcome:
        """With --certificate, a proof with the derivation `node()` (`derivation.py`)."""
        if certify and o.status == "valid":
            o.certificate = {"kind": "proof", "derivation": node()}
        return o

    def houdini(names: Optional[List[str]] = None, users_: Optional[int] = None) -> dict:
        return derivation.houdini(invs, user_invariants, names, users_)

    # Houdini once per file: with the cutoffs of its steps in parameterized mode
    invs = _entry(context, program, cut.steps if ghost else users, mode, expand, invgen,
                  user_invariants, ghost)
    nonlinear = is_nonlinear(program)
    # an existential over numbers in positive position: Kind 2 leaves the checks on free
    # values undecided, z3 directly may decide them (`direct.py`)
    numeric = has_witness(prop.formula)
    # the solvers of its checks on free values through Kind 2 (Houdini: `_Invariants.make`)
    plan = _strategy(program)
    free_solvers = (plan.int_witness if has_witness(prop.formula, types=(S.INT, S.UINT))
                    else plan.free)
    direct_cases: Dict[tuple, Optional[_DirectCases]] = {}
    # whether the exact checks go to z3 directly: [tried, applicable]; tried false until the
    # first exact check, applicable false once one is outside the fragment
    direct_concrete = [numeric, False]
    # the property with its quantifiers moved for the exact checks by enumeration
    # (`enumeration.py`: integer programs, existentials over the arguments of calls); None if
    # they do not apply
    enum_formula = enumeration.prepare(program, prop)
    # the tests of the premise before the exact checks of the fuzz task, by number of users
    # (`extend.premise_test`, DESIGN.md Sect. 7.12); with the enumeration, its quick runs
    # decide such states already
    premise_tests: Dict[int, Optional[Callable]] = {}
    # the exact checks at the states of the interpreter by splitting the finite quantifiers
    # (`split.py`), on real programs, for properties with modalities whose methods are
    # variables: Kind 2 gets them as one large program (lending_amm_real_v3
    # Liquidation_attack_any, 3 users: 19 million characters, encoded in 40 s, unknown after
    # 900 s at a counterexample state, which the split decides in 41 s, 2026-12-18)
    split_concrete = (SPLIT and enum_formula is None
                      and _has_method_variable(prop.formula))
    splitters: Dict[int, Splitter] = {}          # by `Checks` (number of users)
    # the time of the last encoding of an exact check for Kind 2, by `Checks`: a check with
    # less time left does not start one (it is not bounded by the budget: 12-40 s on
    # lending_amm_real, for exact checks of 1.5 s)
    encoding_seconds: Dict[int, float] = {}
    # the time spent by the exact checks of `split_or_kind2` and their decisions, by
    # `Checks` and method
    exact_costs: Dict[int, Dict[str, list]] = {}

    def outside_premise(m: int, st) -> bool:
        """Whether st, a state with m users, is outside the premise of the property: then it
        is no counterexample, and gets no exact check."""
        if not extend.PREMISE_FILTER or enum_formula is not None:
            return False
        if m not in premise_tests:
            premise_tests[m] = extend.premise_test(prop, invs.checks_for(m).enc.system)
        test = premise_tests[m]
        return test is not None and not test(st)

    def exact(checks: Checks, literal: L.LExpr, budget: float,
              kept: Optional[dict] = None, cheap: bool = False,
              enum: bool = True) -> Tuple[str, str]:
        """The property at a concrete state (a record literal), exactly: (status, solver), the
        status "invalid" if it is false there. At a state of the interpreter
        (`kept["state"]`) and with calls whose arguments the enumeration covers
        (`enumeration.py`), a quick enumeration first. Then, with an existential over numbers,
        z3 directly (`_direct_concrete`); if undecided, the full enumeration; then Kind 2 with
        the time left. With `cheap` (the many states of the search towards the premise,
        `extend.py`, most of which satisfy the property), the enumeration only; without
        `enum`, no enumeration (it was undecided there). Its Kind 2 program is kept in `kept`,
        if given, for a later check of the same state. On a real program, for a property
        with modalities whose methods are variables: the split of its finite quantifiers
        (`split.py`) and Kind 2, in the order of `split_or_kind2`."""
        end = time.time() + budget
        status, s = "inapplicable", ""
        state = kept.get("state") if kept is not None else None
        if split_concrete and state is not None:
            return split_or_kind2(checks, literal, state, end, kept)
        enum = enum and enum_formula is not None and state is not None
        if enum:
            # a few runs of the interpreter first: they decide most states at once (most
            # proposals of the completion towards the premise satisfy the property)
            r, _ = enumeration.evaluate(enum_formula, checks.enc.system, state,
                                        deadline=end, limit=enumeration.QUICK_CASES,
                                        total=enumeration.QUICK_CASES)
            if r is not None:
                return ("valid" if r else "invalid"), "enumeration"
            if cheap:
                r, _ = enumeration.evaluate(enum_formula, checks.enc.system, state, deadline=end)
                return ("unknown", "") if r is None else (("valid" if r else "invalid"),
                                                          "enumeration")
        if direct_concrete[0]:
            # decided checks take 1-2 s on the AMM; an undecided one must not take the
            # time of the next candidates (amm_real_v4 Sandwich_slippage: 14 s, the whole
            # budget of the round, on its first candidate)
            status, s = _direct_concrete(checks, prop, literal,
                                         min(budget * 3 / 4, DIRECT_EXACT_SECONDS))
            # the fragment does not depend on the state: no more translations
            direct_concrete[0] = direct_concrete[1] = status != "inapplicable"
        if status not in ("valid", "invalid") and enum:
            # the reference interpreter on finitely many argument vectors (Lemma 3 of
            # `enumeration.py`), with half of the time left; undecided: as before, with the
            # rest (where Kind 2 decides, an undecided enumeration took 33 s of each check on
            # lending_int Liquidation_attack_any, and the row was lost, 2026-12-15)
            r, _ = enumeration.evaluate(enum_formula, checks.enc.system, state,
                                        deadline=time.time() + (end - time.time()) / 2)
            if r is not None:
                return ("valid" if r else "invalid"), "enumeration"
        # Kind 2 only outside the fragment: it decided none of these checks in our runs
        if status == "inapplicable":
            return kind2_exact(checks, literal, end, kept)
        return status, s

    def kind2_exact(checks: Checks, literal: L.LExpr, end: float, kept: Optional[dict],
                    short: bool = False) -> Tuple[str, str]:
        """The exact check by Kind 2, until `end`. With `short` (`split_or_kind2`), its
        program is not made with less time left than the last one took (`encoding_seconds`);
        otherwise it is, and kept for a later check of the state (`pending`)."""
        left = end - time.time()
        if left <= 1:
            return "unknown", ""
        if kept is None or "lustre" not in kept:
            if short and left < encoding_seconds.get(id(checks), 0.0):
                return "unknown", ""
            t = time.time()
            saved = lustre_subst.DEADLINE
            if short:
                # the first program may take longer than the budget (34 s for 15 s on
                # lending_amm_real_v3 Liquidation_attack_any): the encoders stop at `end`,
                # and the time is a lower bound for the next one
                lustre_subst.DEADLINE = min(saved or math.inf, end)
            try:
                lus = checks.concrete_check(prop, literal)
            except EncodingTimeout:
                if not short or saved is not None and time.time() >= saved:
                    raise
                encoding_seconds[id(checks)] = max(encoding_seconds.get(id(checks), 0.0),
                                                   time.time() - t)
                return "unknown", ""
            finally:
                lustre_subst.DEADLINE = saved
            encoding_seconds[id(checks)] = time.time() - t
            if kept is not None:
                kept["lustre"] = lus
        lus = kept["lustre"] if kept is not None else lus
        left = end - time.time()        # the encoding took some (12-15 s on lending)
        if left <= 1:
            return "unknown", ""
        status, _, s = _free_run(lus, [prop.name], left, free_solvers)
        return status, s

    def split_part(checks: Checks) -> float:
        """The part of the time of the split in `split_or_kind2` (by `Checks`): (its
        decisions + SPLIT_PRIOR) / (all decisions + 1). Kind 2 is the default, and the split
        earns its part by deciding states."""
        costs = exact_costs.setdefault(id(checks), {"split": [0.0, 0], "kind2": [0.0, 0]})
        return (costs["split"][1] + SPLIT_PRIOR) / (costs["split"][1] + costs["kind2"][1] + 1)

    def split_or_kind2(checks: Checks, literal: L.LExpr, state, end: float,
                       kept: Optional[dict]) -> Tuple[str, str]:
        """The exact check of a state of the interpreter by the split (`split.py`) and by
        Kind 2: first the one with the larger part (`split_part`), with its part of the time,
        then the other with the rest. On lending_amm_real_v3 Liquidation_attack_any, Kind 2
        decides no state (19 million characters, unknown after 900 s at a counterexample
        that the split decides in 41 s), and the split decides most states at once (169 in
        38 s); on lending_real, whose calls all go to one contract with 11 methods, the split
        has about 1300 cases and decided no state in 338 s, and Kind 2 decides the
        counterexample in 19 s (2026-12-18).

        Parts by the time per decision of each method, (time + 1 s) / (decisions + 1),
        shared the time evenly between two methods that decided nothing yet: on
        lending_real Liquidation_attack_any, the split took the whole budget of the second
        check of the counterexample, and Kind 2 decided it a round later (317-319 s for the
        row; 150 s with KINDHML_SPLIT=0, the same version otherwise, 2026-12-18)."""
        costs = exact_costs.setdefault(id(checks), {"split": [0.0, 0], "kind2": [0.0, 0]})
        part = split_part(checks)
        order = ("split", "kind2") if part >= 0.5 else ("kind2", "split")
        first = max(part, 1 - part)
        for k, method in enumerate(order):
            left = end - time.time()
            if left <= 1:
                break
            # the split has all the time when Kind 2 would not run in its part (no program
            # yet, and less time than the last one took to build): on
            # lending_amm_real_v3 Liquidation_attack_any, half of the budget of every
            # undecided state was left unused so (2026-12-18)
            alone = (method == "split" and (kept is None or "lustre" not in kept)
                     and left * (1 - first) < encoding_seconds.get(id(checks), 0.0))
            until = time.time() + (left * first if k == 0 and not alone else left)
            t = time.time()
            if method == "split":
                if id(checks) not in splitters:
                    splitters[id(checks)] = Splitter(checks)
                r = splitters[id(checks)].check(prop, state, until - time.time())
                status, s = (("unknown", "") if r is None
                             else (("valid" if r else "invalid"), SPLIT_SOLVER))
            else:
                status, s = kind2_exact(checks, literal, until, kept, short=True)
            costs[method][0] += time.time() - t
            if status in ("valid", "invalid"):
                costs[method][1] += 1
                return status, s
        return "unknown", ""

    def keep_program(checks: Checks, kept: dict):
        """Before an undecided state of `split_or_kind2` waits in `pending`: its Kind 2
        program, built now while Kind 2 is the method preferred, so that its next checks
        only run it. As before the split, when every exact check built its program whatever
        its budget: on lending_real Liquidation_attack_any, a counterexample takes 8 s to
        build and 19 s to run; built in its next check, it was decided a round later (the
        rounds double: 316-319 s for the row, against 147-152 s, 2026-12-18)."""
        if split_concrete and "lustre" not in kept and kept.get("literal") is not None \
                and split_part(checks) < 0.5:
            t = time.time()
            kept["lustre"] = checks.concrete_check(prop, kept["literal"])
            encoding_seconds[id(checks)] = time.time() - t

    robustness: Dict[int, robust.Robustness] = {}      # by `Checks` (number of users)

    def premise_state(checks: Checks, fuzzer: Fuzzer, st, budget: float,
                      kept: dict) -> Tuple[str, str]:
        """The exact check of a state of the search towards the premise (`extend.py`). On an
        integer program: the enumeration; if undecided, the filter of the random candidates
        (`Fuzzer.violates`, the bounded evaluation) and, if it finds the property false
        there, the exact check without the enumeration (Kind 2). The enumeration does not
        decide the counterexamples of lending_int Liquidation_attack_any and
        Liquidation_defence, which Kind 2 refutes; both rows were lost without this
        (2026-12-15). On a real program: the filter of the robustness (`robust.py`), then the
        exact check, within PREMISE_EXACT_SECONDS."""
        end = time.time() + budget
        if enum_formula is None:
            # a real program: the exact check only where the robustness of the property, with
            # numbers sampled from the state, is negative (`robust.py`). On
            # lending_amm_real_v2 Liquidation_attack_exists, every counterexample among the
            # states of the walks had it negative, and 1-3% of the others; it costs about 90
            # ms, an exact check (z3) 1.5 s; without it, the exact checks of the walks
            # reached 837 states of the premise in 3600 s, none a counterexample (2026-12-18)
            if id(checks) not in robustness:
                robustness[id(checks)] = robust.Robustness(checks.enc.system)
            if not robustness[id(checks)].negative(prop.formula, st):
                return "unknown", ""
            kept["literal"] = state_literal(st, checks.enc.system, checks.enc)
            # the split check (`split.py`) has the time left while it is the method preferred
            # (`split_or_kind2`): its cost is bounded by its cases (126 on lending_amm_real_v3
            # Liquidation_attack_any, 41 s), and it decides most states that the filter lets
            # through fast (0.2 s). Not while Kind 2 is preferred: on lending_real
            # Liquidation_attack_any, the filter let nearly every state of the premise
            # through, and each check of Kind 2 builds a program (8 s)
            full = split_concrete and split_part(checks) >= 0.5
            return exact(checks, kept["literal"],
                         budget if full else min(budget, PREMISE_EXACT_SECONDS), kept)
        status, s = exact(checks, None, budget, kept, cheap=True)
        if status == "unknown" and end - time.time() > 1 \
                and fuzzer.violates(prop, st, end - time.time()) and end - time.time() > 1:
            kept["literal"] = state_literal(st, checks.enc.system, checks.enc)
            status, s = exact(checks, kept["literal"], end - time.time(), kept, enum=False)
        return status, s

    def fuzz_found(txs: list, st, m: int, s: str, method: str = "fuzz",
                   kept: Optional[dict] = None) -> Outcome:
        """The outcome of a candidate of the fuzzer with m users refuted by its exact check
        (method "extend": a state of the fuzzer completed by the solver, `extend.py`), with
        the initial state of its trace (`fuzz.Trace.st0`), and with --certificate its
        certificate (`kept`: that of the exact check, with its Kind 2 program if any)."""
        res = kind2.PropertyResult(prop.name, "invalid", len(txs), method, time.time() - start)
        named = {x for tx in txs for x in [tx.sender, tx.contract]
                 + [v for v in tx.args.values() if isinstance(v, str)]}
        system = invs.checks_for(m).enc.system
        st0 = getattr(txs, "st0", None)
        o = Outcome(prop, res, [], s, method, trace="; ".join(describe_tx(tx) for tx in txs))
        if st0 is not None:
            o.initial = certificate.initial_json(st0, system)
        if certify:
            o.certificate = fuzz_certificate(list(txs), st0, st, m, s, method, kept)
        o = scoped(o, m, final=state_paths(st, system), participants=named)
        o.users = m
        return o

    def fuzz_certificate(txs: list, st0, st, m: int, s: str, method: str,
                         kept: Optional[dict]) -> dict:
        """The certificate of a counterexample of the fuzzer (`fuzz_found`): its trace from
        st0, replayed by the reference interpreter, must reach the state st of the fuzzer."""
        checks = invs.checks_for(m)
        system = checks.enc.system
        if st0 is None:
            return {"kind": "none", "note": "the trace of the fuzzer has no initial state"}
        cert = certificate.counterexample(system, st0, txs, method)
        final = certificate.replay(system, st0, txs)[-1]
        if not certificate.same_state(final, st):
            return {"kind": "none",
                    "note": "the trace replayed from its initial state does not reach the state"
                            " of the fuzzer (an error of the tool)"}
        cert["refutation"] = _refutation(program, checks, prop, final, CERTIFY_SECONDS,
                                         hint=s, lustre=(kept or {}).get("lustre"),
                                         solvers_=free_solvers)
        return cert

    budget = FIRST_BUDGET
    proof_open, target, engines, kind2_open = True, None, extra_args, side.kind2
    searching = side.search             # false after a proof by Kind 2 with users < goal
    k2_users = users                    # Kind 2: one more user after each such proof
    k2_lustre: Optional[str] = None     # its program, made at its first run
    k2_with: Optional[tuple] = None     # the invariants of Houdini in it (`k2_invariants`)
    k2_known: Optional[tuple] = None    # those sent by the proof lane ("proved" facts)
    k2_note = ""                        # the last run of Kind 2 after such a proof, if undecided
    target_users = users                # the users of the counterexample to induction
    guide: Optional[Dict[tuple, object]] = None     # its known values, for the fuzzer
    witness_guide = False               # the guide is a target of the witness side
    inputs: Dict[str, list] = {}        # and those of its universal variables, by name
    premises: List[List[str]] = []
    witnesses: List[list] = []          # the maps of the witness premises of each premise set
    attempts: Optional[List[tuple]] = None
    # the checks of the partial instances of the property (`numwit.partial_instances`), once
    # Houdini has ended: [instance index, description, instance, premise set, set index];
    # None until made
    partial: Optional[List[list]] = None
    partial_next = 0                    # the next one to check (in turn, across rounds)
    partial_budget = FIRST_BUDGET       # the budget of each check (doubled after each cycle)
    refuted_sets: List[set] = []        # premise sets under which the property was refuted
    # while Houdini runs: (premise sets, witness maps, attempts) on the lemmas only, without
    # its invariants (`early_proof`); None until made
    early: Optional[Tuple[List[List[str]], List[list], List[tuple]]] = None
    # the programs of the attempts, made once: with existentials over methods, each took 3-11 s,
    # twice per round (lending-simple-real Liquidation_attack_any, 2026-10-25)
    programs: Dict[tuple, Tuple[str, List[str]]] = {}
    # the candidates of the fuzzer whose exact check was undecided: [transactions, state, users,
    # literal and program, tries] (`fuzz_found`)
    pending: List[list] = []
    # the completion of fuzzer states by the solver (`extend.py`): on nonlinear contracts (on
    # linear ones, BMC towards the counterexample to induction finds the narrow states), on
    # the sides without ghost sums: towards the negation of the property and towards its
    # premise (`extend.premise`), those that apply, by number of users
    complete_on = COMPLETION and nonlinear and not ghost
    completions: Dict[int, List[extend.Completion]] = {}
    # the last run of Kind 2 on the transition system ended without a verdict (its share
    # then goes to fuzzing, on nonlinear contracts)
    kind2_failed = False
    last = Outcome(prop, kind2.PropertyResult(prop.name, "unknown"), [])

    def check_pending(until: float) -> Optional[Outcome]:
        """The undecided candidates of earlier rounds, each checked again until `until`:
        a counterexample, or None."""
        nonlocal last
        for cand in list(pending):
            left = until - time.time()
            if left <= 1:
                break
            txs, st, m, kept = cand[:4]
            cand[4] += 1
            status, s = exact(invs.checks_for(m), kept["literal"], left, kept)
            if status == "invalid":
                o = fuzz_found(txs, st, m, s, kept.get("method", "fuzz"), kept)
                if o.status == "invalid":
                    return o
                o.cti, last = last.cti, o
            if status != "unknown" or cand[4] >= PENDING_TRIES:
                pending.remove(cand)
        return None

    def k2_invariants() -> Optional[tuple]:
        """The invariants of Houdini for the program of Kind 2 (`kind2_invariants`): (the
        names proved, the users from which they hold), once Houdini has ended (in this
        process, or in the proof lane) and if they hold with k2_users users: in parameterized
        mode, for every number of users from `users` on; otherwise, for `users` only."""
        if kind2_invariants == "none":
            return None
        known = (invs.proved, invs.users) if invs.proved is not None else k2_known
        if known is None:
            return None
        return known if (k2_users >= known[1] if ghost else k2_users == known[1]) else None

    def k2_program() -> str:
        """The program of Kind 2, made again when its users or invariants change."""
        nonlocal k2_lustre, k2_with
        inv = k2_invariants()
        if k2_lustre is None or inv != k2_with:
            k2_with = inv
            assumed = [] if inv is None else proved_formulas(program, user_invariants, inv[0])
            k2_lustre = lustre_for(program, prop, k2_users, mode, expand, ghost_sums=ghost,
                                   assumed=assumed, assume_as=kind2_invariants)
        return k2_lustre

    def _kind2_proof(o: Outcome, m: int, ghost_: bool, inv: Optional[tuple]) -> dict:
        """Rule K for a proof of Kind 2 with m users, with the invariants `inv` of Houdini
        (names, users) asserted (rule H) or as a property; the Houdini may have run in the
        proof lane, with the same candidates (`_entry`), the generated ones among the names
        included."""
        if inv is None:
            return derivation.kind2(m, o.method, o.solver, ghost_, LEMMAS)
        h = None
        if kind2_invariants == "assert":
            declared = {r.name for r in _declared(program, user_invariants)}
            h = houdini(list(inv[0]), inv[1])
            h["generated"] = sorted(set(h["generated"]) | {
                n for n in inv[0] if n not in declared and n not in invs.checks.axioms})
        return derivation.kind2(m, o.method, o.solver, ghost_, LEMMAS, list(inv[0]),
                                kind2_invariants, user_invariants, h)

    def k2_stop() -> bool:
        """A lane of Kind 2, whose run has no invariants of Houdini: whether the proof lane
        has sent them (the run then stops; the next one has them)."""
        return any(invs.key in f.get("proved", {}) for f in lane.peek())

    def attempts_on(prem: List[List[str]]) -> Tuple[List[list], List[tuple]]:
        """The witness maps of each premise set of `prem` and the attempts of the proof task on
        them: (premise set, split, witness premises, by z3 directly). With an existential over
        numbers, z3 directly first, split into cases (`_direct_check`); in parameterized
        mode, the witness premises of the sums of the check, if their users fit in the cutoff
        of the side, so that the proof holds from it on."""
        wits = [invs.checks.witness_maps(p, prop) if ghost else [] for p in prem]
        forms = ([(True, True)] if numeric else []) + [(False, False), (True, False)]
        return wits, [(i, split, w, d) for w in (False, True)
                      for i in range(len(prem)) for split, d in forms
                      if not w or (wits[i] and users >= max(
                          1, invs.checks.property_count(prem[i], prop, wits[i])))]

    def early_proof(b: float) -> Optional[Outcome]:
        """The proof task while Houdini runs: the attempts on the premise sets of the lemmas
        only (fewer premises are always sound), each within `b` seconds; a proof, or None. A
        counterexample here may be unreachable, as the invariants of Houdini are missing: it
        only ends its attempt (and those with fewer premises), and gives no target to the
        search. Once Houdini has ended, the proof task starts again with its invariants."""
        nonlocal early
        if early is None:
            prem = invs.checks.premises(prop, list(invs.checks.axioms))
            early = (prem, *attempts_on(prem))
        prem, wits, todo = early
        for a in list(todo):
            if a not in todo:
                continue
            i, split, w, d = a
            left = None if deadline is None else deadline - time.time()
            if left is not None and left <= 1:
                break
            ws = wits[i] if w else []
            u = (max(1, invs.checks.property_count(prem[i], prop, ws)) if ghost else users)
            key = ("early", u, i, w)
            if not d and direct_cases.get(key) is not None:
                todo.remove(a)              # z3 directly checks these premises
                continue
            if d:
                b3 = 3 * b if left is None else min(3 * b, left)
                status, _, s, _ = _direct_check(invs.checks_for(u), prop, prem[i], ws, b3,
                                                direct_cases, key)
                if status == "inapplicable":
                    todo.remove(a)
                    continue
            else:
                if ("early", u, i, split, w) not in programs:
                    programs["early", u, i, split, w] = invs.checks_for(u).property_check(
                        prop, prem[i], split, ws)
                lus, names = programs["early", u, i, split, w]
                status, _, s = _free_run(lus, names, b if left is None else min(b, left),
                                         free_solvers)
            if status == "valid":
                # Houdini has not ended: the premises are built-in facts only
                return proof(scoped(_valid(prop, "invariants", time.time() - start, s),
                                    max(invs._proved_users([]), u), u),
                             lambda: derivation.free(houdini([], 1 if ghost else users), u,
                                                     prem[i], split or d, w, d, s))
            if status == "invalid":
                strongest = i == len(prem) - 1
                todo[:] = [x for x in todo if x[2] != w or not (strongest or x[0] == i)]
        return None

    def partial_round(b: float) -> Optional[Outcome]:
        """The partial instances of the property (`numwit.partial_instances`), at most
        PARTIAL_SHARE budgets `b` in all, after the attempts on the property of each round
        (with `PARTIAL_FIRST`, also once with b = 3 FIRST_BUDGET before the first attempts
        after Houdini). Each
        instance is checked with each of its premise sets (those of `Checks.premises`, then all
        the assumed invariants, `PARTIAL_ALL_PREMISES`), the pairs in turn from where the last
        round stopped; each check gets `partial_budget` (z3 directly: 3 times that), which
        starts at FIRST_BUDGET and doubles after each cycle over the pairs, at most `b`. A
        refuted check drops the pairs of its instance with that set and the smaller ones (fewer
        premises refute it too); an undecided one stays. On an exact side, a set that refuted
        the property drops the pairs with its subsets. A proof of an instance is one of the
        property, which it implies; a refuted instance says nothing about the property.

        On lending-amm (real) Liquidation_attack_exists, no check of the property was decided,
        while its instance with the amount of the first swap fixed was proved: in 0.9 s with
        all the 24 assumed invariants, in 93 s with the 22 of the first set of
        `Checks.premises`, not in 120 s with the 23 of the second; and Houdini ended late, when
        the budget of the rounds was already large (2026-12-13 and 12-14; found on these
        rows)."""
        nonlocal partial, partial_next, partial_budget
        if partial is None:
            partial = []
            try:
                found = numwit.partial_instances(program, prop) if numeric else []
            except (OutOfFragment, KindHMLError, NotImplementedError, ValueError, TypeError,
                    KeyError, IndexError, RecursionError):
                found = []
            every = invs.assumed()
            for k, (text, inst) in enumerate(found):
                prem = invs.checks.premises(inst, every)
                if PARTIAL_ALL_PREMISES and every and sorted(every) not in [sorted(x)
                                                                           for x in prem]:
                    prem = prem + [list(every)]
                partial += [[k, text, inst, x, i] for i, x in enumerate(prem)]
        # a premise set under which the property was refuted (with the users of this exact
        # side) refutes every instance, which implies it, and so does each of its subsets:
        # such pairs are dropped
        kept = [x for x in partial if not any(set(x[3]) <= r for r in refuted_sets)]
        if len(kept) < len(partial):
            partial, partial_next = kept, 0
        end = time.time() + PARTIAL_SHARE * b
        while partial:
            left = end - time.time()
            if deadline is not None:
                left = min(left, deadline - time.time())
            if left <= 1:
                break
            if partial_next >= len(partial):
                partial_next = 0
                partial_budget *= 2
            k, text, inst, prem, i = partial[partial_next]
            pb = min(partial_budget, b)
            try:
                u = max(1, invs.checks.property_count(prem, inst)) if ghost else users
            except OutOfFragment:
                status, u, s = "invalid", users, ""      # not checked: dropped
            else:
                checks_u = invs.checks_for(u)
                key = ("partial", text, u, i)
                status, _, s, _ = _direct_check(checks_u, inst, prem, [], min(3 * pb, left),
                                                direct_cases, key)
                by_z3 = status != "inapplicable"
                if status == "inapplicable":
                    if key not in programs:
                        programs[key] = checks_u.property_check(inst, prem)
                    lus, names = programs[key]
                    status, _, s = _free_run(lus, names, min(pb, left), free_solvers)
            if status == "valid":
                o = scoped(_valid(prop, "invariants", time.time() - start, s),
                           max(invs.users, u), u)
                o.scope += f"; for the instance {text} of {prop.name}"
                return proof(o, lambda: derivation.instance(text, inst.formula, derivation.free(
                    houdini(), u, prem, by_z3, False, by_z3, s)))
            if status == "invalid":
                # the pairs of instance k with set index <= i: contiguous, up to this one
                gone = sum(1 for x in partial if x[0] == k and x[4] <= i)
                partial = [x for x in partial if not (x[0] == k and x[4] <= i)]
                partial_next += 1 - gone
            else:
                partial_next += 1
        return None

    def lane_done() -> bool:
        """Whether no task of the lane can decide any more."""
        houdini, proofs = invs.proved is not None, invs.proved is not None and not proof_open
        finished = {"invariants": houdini, "proof": proofs,
                    "reach": proofs and not (target and searching),
                    "fuzz": not searching,
                    "extend": not (searching and complete_on)
                    or completions.get(users) == [],
                    "kind2": not kind2_open}
        return all(finished[t] for t in lane.tasks)

    while True:
        for task in ("invariants", "proof", "reach", "fuzz", "extend", "kind2"):
            # the conditions are evaluated in turn: a counterexample found by "proof" is
            # searched for by "reach" in the same round
            if lane is not None:
                # a lane (`parallel.py`): the facts of the other lanes of the side, its own
                # tasks only, and its own end
                for fact in lane.pull():
                    if "guide" in fact and (guide is None or witness_guide
                                            or not fact.get("witness")):
                        target_users, guide, inputs = (fact["target_users"], fact["guide"],
                                                       fact["inputs"])
                        witness_guide = bool(fact.get("witness"))
                        last.cti = last.cti or fact["cti"]
                        direct_concrete[1] = direct_concrete[1] or fact["direct"]
                    if fact.get("searching") is False:
                        searching = False
                    if invs.key in fact.get("proved", {}):
                        k2_known = fact["proved"][invs.key]
                if lane_done():
                    return scoped(last, users)
                if task not in lane.tasks:
                    continue
            elif not (searching or kind2_open) and invs.proved is not None and not proof_open:
                return scoped(last, users)          # no task can decide for goal
            if task == "invariants" and invs.proved is not None:
                if prop.invariant and invs.holds(prop.name):
                    return proof(scoped(_valid(prop, "inductive", time.time() - start),
                                        invs.users), lambda: derivation.inductive(houdini()))
                continue
            if task == "proof" and (not proof_open if invs.proved is not None
                                    else early is not None and not early[2]):
                continue
            if task == "reach" and not (target and searching):
                continue
            if task == "fuzz" and not searching:
                continue
            if task == "extend":
                if not (searching and complete_on):
                    continue
                if users not in completions:
                    # towards the premise: its many states are checked cheaply first
                    # (`premise_state`: by enumeration on integer programs, by the robustness
                    # on real ones)
                    goal = extend.premise(prop) if extend.PREMISE else None
                    comps = [extend.Completion.make(invs.checks_for(users), prop)]
                    if goal is not None:
                        comps.append(extend.Completion.make(invs.checks_for(users), prop, goal))
                    completions[users] = [c for c in comps if c is not None]
                if not completions[users]:
                    continue
            if task == "kind2" and not kind2_open:
                continue
            left = None if deadline is None else deadline - time.time()
            if left is not None and left <= 0:
                return scoped(last, users)
            b = budget if left is None else min(budget, left)
            # an existential over numbers checked by z3 directly: fuzzing gets the share of
            # Kind 2 (on the transition system, no such property was decided in 600 s; on
            # amm_real_v4 Sandwich_slippage, the guided search got 1-2 s per round, too
            # little for a trace, while alone it finds the counterexample at once)
            direct_on = any(v is not None for v in direct_cases.values())
            # so too when the program of Kind 2 is large: on lending Liquidation_attack_any
            # (5.6-17 MB, existentials over methods) it gave no answer in 60 s, while the
            # fuzzer got 3-12 s per round; the rows Kind 2 decided in our runs had programs
            # of at most 0.42 MB (2026-10-25)
            large = k2_lustre is not None and len(k2_lustre) > KIND2_LARGE
            # and so too, on nonlinear contracts, once a run of Kind 2 on the transition
            # system has ended without a verdict: on lending_int_v2 Health_non_interference,
            # its runs took 323 s of 600 without an answer, and the completion of fuzzer
            # states got 39 s (2026-11-05). A run that decides is not affected
            light = direct_on or large or (nonlinear and kind2_failed)
            if task == "fuzz" and light:
                b = KIND2_SHARE * budget if left is None else min(KIND2_SHARE * budget, left)
            if task == "kind2":
                # With a time limit and linear arithmetic, Kind 2 gets all the time left: it
                # restarts from scratch at each run, and the other tasks succeed in seconds
                # or not at all. With nonlinear arithmetic, Kind 2 rarely concludes, and the
                # rounds go on; so do they if other sides have their rounds.
                b = (1 if light else KIND2_SHARE) * budget
                # nor while the invariants of Houdini for its program are to come
                # (`kind2_invariants`); a lane of Kind 2 is stopped when they come instead
                waits = kind2_invariants != "none" and invs.proved is None and k2_known is None
                if left is not None:
                    b = min(b, left) if nonlinear or not side.alone() or waits else left
                if lane is not None and lane.tasks == {"kind2"}:
                    b = left                # its own worker: one run, no restarts
            if task == "invariants":
                _houdini_pass(invs, b, lane.publish if lane is not None else side.publish)
                if invs.proved is not None and prop.invariant and invs.holds(prop.name):
                    return proof(scoped(_valid(prop, "inductive", time.time() - start),
                                        invs.users), lambda: derivation.inductive(houdini()))
            elif task == "proof" and invs.proved is None:
                # Houdini has not ended: the attempts without its invariants. Before
                # 2026-12-03 the proof task waited for Houdini; on lending-amm (three
                # contracts; run r3, 2 cores), Houdini did not end within the 3600 s of a
                # row, and no row was decided
                o = early_proof(b)
                if o is not None:
                    return o
            elif task == "proof":
                # forms to try: for each premise, from the smallest, the property as one
                # Kind 2 property
                # and split into cases; a counterexample under the last premise (the
                # strongest) is the state searched for by "reach" (`attempts_on`)
                if attempts is None:
                    premises = invs.checks.premises(prop, invs.assumed())
                    witnesses, attempts = attempts_on(premises)
                    if numeric and PARTIAL_FIRST:
                        # a short first cycle of the partial instances, before the first
                        # attempts on the property, whose budget has grown while Houdini ran
                        # (on lending-amm (real) Liquidation_attack_exists: 384 s, and the
                        # partial round after the attempts was never reached in 1200 s;
                        # 2026-12-14, found on this row)
                        o = partial_round(3 * FIRST_BUDGET)
                        if o is not None:
                            return o
                for a in list(attempts):
                    if a not in attempts:
                        continue
                    i, split, w, d = a
                    left = None if deadline is None else deadline - time.time()
                    if left is not None and left <= 1:
                        break
                    b = budget if left is None else min(budget, left)
                    # parameterized mode: the cutoff of this check, with these premises
                    ws = witnesses[i] if w else []
                    u = (max(1, invs.checks.property_count(premises[i], prop, ws)) if ghost
                         else users)
                    answer: Optional[direct.Answer] = None
                    if not d and direct_cases.get((u, i, w)) is not None:
                        # z3 directly checks these premises: through Kind 2, such checks were
                        # never decided (none of 29 rows in 600 s), and they take time from
                        # the other tasks
                        attempts.remove(a)
                        continue
                    if d:
                        # the time of the two Kind 2 forms too, which it replaces
                        b3 = 3 * budget if left is None else min(3 * budget, left)
                        status, refuted, s, answer = _direct_check(
                            invs.checks_for(u), prop, premises[i], ws, b3, direct_cases,
                            (u, i, w))
                        if status == "inapplicable":
                            attempts.remove(a)
                            continue
                    else:
                        if (u, i, split, w) not in programs:
                            programs[u, i, split, w] = invs.checks_for(u).property_check(
                                prop, premises[i], split, ws)
                        lus, names = programs[u, i, split, w]
                        status, refuted, s = _free_run(lus, names, b, free_solvers)
                    if status == "valid":
                        return proof(scoped(_valid(prop, "invariants", time.time() - start, s),
                                            max(invs.users, u), u),
                                     lambda: derivation.free(houdini(), u, premises[i],
                                                             split or d, w, d, s))
                    if status == "invalid":
                        # fewer premises refute it too: after the strongest, no attempt of
                        # this kind is left
                        strongest = i == len(premises) - 1
                        if not ghost:       # the same users in the checks of the instances
                            refuted_sets.append(set(premises[i]))
                        attempts = [x for x in attempts
                                    if x[2] != w or not (strongest or x[0] == i)]
                        proof_open = bool(attempts)
                        if strongest and not w:
                            if answer is not None:
                                # in the fragment on free states, so at concrete states too
                                direct_concrete[1] = direct_concrete[0]
                                # the state variables of the check, if all rational: a
                                # reachable state that agrees on them violates the property
                                target = ({} if any(p.startswith("s.") for p in answer.missing)
                                          else {p: direct.literal(v)
                                                for p, v in answer.values.items()
                                                if p.startswith("s.")})
                            else:
                                left = None if deadline is None else deadline - time.time()
                                out = kind2.run(lus, b if left is None else max(min(b, left), 1),
                                                solver=s, extra_args=LIGHT_ENGINES, cex=True)
                                res = next((p for p in out.properties if p.name == refuted),
                                           None)
                                target = state_values(res.counterexample) if res else {}
                            model = (answer.values if answer is not None
                                     else _stream_inputs(res.counterexample if res else None))
                            target_users = u
                            last.cti = describe_state(target) + _inputs(model)
                            inputs = _input_values(model)
                            known: set = set()
                            enc = invs.checks_for(u).enc
                            st = state_from_values({p: python_constant(v)
                                                    for p, v in target.items()},
                                                   enc.system, enc, known=known)
                            have = locations(st)
                            guide = {loc: have[loc] for loc in known if loc in have} or None
                            if lane is not None:
                                lane.publish({"target_users": u, "guide": guide,
                                              "inputs": inputs, "cti": last.cti,
                                              "direct": direct_concrete[1]})
                if proof_open and numeric:
                    # the property is still open: its partial instances
                    o = partial_round(budget)
                    if o is not None:
                        return o
            elif task == "fuzz":
                deadline_fuzz = time.time() + b
                targets = context.get(("witness targets", prop.name))
                if (guide is None or witness_guide) and targets and not ghost:
                    # the last target of the witness side (`_witness_rounds`)
                    fact = targets[-1]
                    target_users, guide, inputs = (fact["target_users"], fact["guide"],
                                                   fact["inputs"])
                    last.cti = last.cti or fact["cti"]
                    witness_guide = True
                # the undecided candidates of earlier rounds first, with this larger budget:
                # on lending-simple-real Liquidation_attack_any, a candidate took 45-160 s to
                # find and 12-15 s to encode, then Kind 2 refuted it in 31 s. At most a part of
                # the window (PENDING_SHARE), so that the search goes on: with all of it, a
                # candidate where the property holds, whose exact check stayed undecided,
                # stopped the search for PENDING_TRIES rounds (lending_int_v2
                # Liquidation_attack_any, 2-user side: 13 + 128 + 256 s, 2026-11-09)
                o = check_pending(time.time() + PENDING_SHARE * (deadline_fuzz - time.time()))
                if o is not None:
                    return o
                # first towards the counterexample to induction, if any, then at random; the
                # first search gets half of the time, the last all the time left. A search
                # gives a few candidates at a time, so it is repeated until its time is over:
                # with only one call per round, the exact checks of a property with an
                # existential over numbers (each about 1 s, `direct.py`) were too few to reach
                # the counterexample of amm_simple_real_v3 Sandwich_slippage in 300 s, which
                # the loop alone finds in 12 s
                # with cheap exact checks (z3 directly), every closest state is a candidate
                # then walks for the premise, with the completion towards it (`extend.py`):
                # only states of the premise can be counterexamples (`extend.premise`), and
                # random traces rarely reach them (3 of about 100,000 states on lending-amm
                # int Liquidation_attack_any, 2026-12-14). In turn, walks towards the premise
                # (the closest state of each, `_closest_states` with `_PremiseDistance`; one
                # at distance 0 is a seed) and, once there are seeds, walks inside it
                # (`_region`), and the local search from the seeds (`robust.py`); their
                # checks are cheap first (`premise_state`). On that row, the 2-user side gave
                # the extend task 122 s of 1200 and the fuzz task 427 s (2026-12-15)
                region = next((c for c in completions.get(users, []) if c.goal is not None
                               and (c.toward is not None or c.seeds)), None)

                def walks(f, t, region=region):
                    t = min(extend.REGION_SECONDS, t)
                    region.fuzz_turn += 1
                    # every other call, the local search from the seeds (`robust.py`); if it
                    # proposes nothing, the walks follow, since `_repeated` ends a search whose
                    # call gives nothing
                    if extend.LOCAL_SEARCH and region.fuzz_turn % 2 == 0:
                        out = region.local_states(f, t)
                        if out:
                            return out
                    region.walk_turn += 1
                    if region.seeds and (region.toward is None or region.walk_turn % 2):
                        return [(txs + [tx], f.interp.step(st, tx)) for txs, st, tx in
                                region._region(f, t)]
                    out = region._closest_states(f, f"fuzz:{prop.name}:premise",
                                                 region.toward, t)
                    for txs, st in out:
                        region._seed(txs, st)
                    return out
                searches = ([(target_users, lambda f, t: f.guided(
                                prop, guide, t, filtered=not direct_concrete[1],
                                values=inputs), False)]
                            if guide else []) \
                    + ([(users, walks, True)] if region is not None else []) \
                    + [(users, lambda f, t: f.candidates(prop, t), False)]
                cut_short = False
                for k, (m, search, cheap) in enumerate(searches):
                    if cut_short:
                        break
                    checks = invs.checks_for(m)
                    end = (deadline_fuzz if k == len(searches) - 1
                           else time.time() + (deadline_fuzz - time.time()) / 2)
                    for txs, st in _repeated(search, invs.fuzzer_for(m), end):
                        # every check has the time left in the window, those of the walks
                        # included: with only the share of the walks, three lending_int rows
                        # refuted through walk states took 1.7 times as long, and
                        # lending_int_v2 Liquidation_attack_any stayed undecided anyway
                        # (DESIGN.md Sect. 7.11, 2026-12-15)
                        left = deadline_fuzz - time.time()
                        if left <= 1:
                            break
                        if lane is not None and lane.waiting():
                            # a fact of another lane (the counterexample to induction): the
                            # next round searches with it
                            cut_short = True
                            break
                        if not cheap and outside_premise(m, st):
                            continue
                        kept = {"literal": (None if cheap else
                                            state_literal(st, checks.enc.system, checks.enc)),
                                "state": st}
                        status, s = (premise_state(checks, invs.fuzzer_for(m), st, left, kept)
                                     if cheap else exact(checks, kept["literal"], left, kept))
                        if status == "invalid":
                            o = fuzz_found(txs, st, m, s + "+premise" if cheap else s,
                                           kept=kept)
                            if o.status == "invalid":
                                return o
                            o.cti, last = last.cti, o       # it does not extend: go on
                        elif status == "unknown" and (
                                "lustre" in kept
                                or split_concrete and kept.get("literal") is not None) \
                                and len(pending) < PENDING_MAX:
                            keep_program(checks, kept)
                            pending.append([txs, st, m, kept, 0])
            elif task == "extend":
                # states of the fuzzer completed by one transaction found by the solver
                # (`extend.py`); the transaction is run by the interpreter, and the property
                # checked exactly at the new state. A task of its own, with 1 budget: as half
                # of the fuzz task, it halved the searches of the fuzzer, and rows refuted by
                # them took a round more (34 lending rows, 600 s: 4825 s against 2429 s on the
                # 25 rows decided by both, 2026-11-06)
                deadline_ext = time.time() + b
                if lane is not None and "fuzz" not in lane.tasks:
                    # the late proposals of the completion, which the fuzz task checks first
                    # when it runs in this process
                    o = check_pending(deadline_ext)
                    if o is not None:
                        return o
                fuzzer, checks = invs.fuzzer_for(users), invs.checks_for(users)
                comps = completions[users]
                for k, comp in enumerate(comps):
                    # the completions share the budget (the time one leaves goes to the next)
                    end_comp = time.time() + (deadline_ext - time.time()) / (len(comps) - k)
                    # towards the premise (`extend.premise`): many proposals, nearly all
                    # satisfying the property; the enumeration alone checks them, and no record
                    # literal is made for them (50,454 proposals in 600 s on lending-amm-int
                    # Liquidation_attack_any, 2 users, 2026-12-15)
                    cheap = comp.goal is not None
                    for txs, st, tx in comp.candidates(fuzzer, end_comp, guide):
                        nxt = fuzzer.interp.step(st, tx)
                        left = end_comp - time.time()
                        if nxt.revert:
                            continue
                        kept = {"literal": (None if cheap else
                                            state_literal(nxt, checks.enc.system, checks.enc)),
                                "state": nxt,
                                "method": "extend"}
                        if left <= 1:
                            # too late for its exact check: the fuzz task of the next round
                            # checks it first (26 of 26 proposals checked on 6 lending rows were
                            # counterexamples, 2026-11-06); not those towards the premise
                            if len(pending) < PENDING_MAX and not cheap:
                                pending.append([txs + [tx], nxt, users, kept, 0])
                            continue
                        status, s = (premise_state(checks, fuzzer, nxt, left, kept) if cheap
                                     else exact(checks, kept["literal"], left, kept))
                        if status == "invalid":
                            # the completion that reached the state, in the solver of the
                            # outcome ("enumeration+premise")
                            o = fuzz_found(txs + [tx], nxt, users,
                                           s + "+premise" if cheap else s, "extend", kept)
                            if o.status == "invalid":
                                return o
                            o.cti, last = last.cti, o
                        elif status == "unknown" and (
                                "lustre" in kept
                                or split_concrete and kept.get("literal") is not None) \
                                and len(pending) < PENDING_MAX:
                            keep_program(checks, kept)
                            pending.append([txs + [tx], nxt, users, kept, 0])
            elif task == "reach":
                lus = invs.checks_for(target_users).reach_check(target)
                if b < _kind2_floor(lus):
                    continue                    # too short to get past the front end
                # a property that needs idle users needs the whole final state (the target may
                # leave out values, e.g. balances that the property does not read)
                out = kind2.run(lus, b, solver="z3", extra_args=["--enable", "BMC"],
                                cex=certify or dual)
                res = next((p for p in out.properties if p.name == "unreachable"), None)
                if res and res.status == "invalid":
                    res.name, res.time = prop.name, time.time() - start
                    final = (final_values(res.counterexample) if res.counterexample
                             else {p: python_constant(v) for p, v in target.items()})
                    o = Outcome(prop, res, out.errors, "z3", "reach", last.cti)
                    if res.counterexample:
                        # its trace and initial state; with --certificate, its certificate,
                        # with an exact check at its final state
                        o = _with_kind2_trace(o, res.counterexample,
                                              invs.checks_for(target_users), program, certify,
                                              free_solvers)
                    o = scoped(o, target_users, final=final,
                               participants=(_participants(res.counterexample,
                                                           invs.checks_for(target_users)
                                                           .enc.system)
                                             if res.counterexample else None))
                    if o.status == "invalid":
                        return o
                    target, last = None, o              # it does not extend: go on
            else:
                lus = k2_program()
                stop = (k2_stop if lane is not None and kind2_invariants != "none"
                        and k2_with is None else None)
                o = kind2_search(prop, lus, b, engines, solver, certify, stop,
                                 order=plan.auto_order)
                if o.stopped:
                    continue                # the next run has the invariants of Houdini
                kind2_failed = o.status not in ("valid", "invalid")
                if o.status == "valid" and side.climb and k2_users < goal:
                    # a proof for k2_users users, not for goal (Kind 2's invariants name
                    # the users): Kind 2 goes on with one more user. No counterexample with
                    # at most k2_users users extends to goal (it would extend to
                    # k2_users), so the other searches stop
                    searching, k2_note = False, ""
                    if lane is not None:
                        lane.publish({"searching": False})
                    last = Outcome(prop, kind2.PropertyResult(prop.name, "unknown"),
                                   o.errors, o.solver, "kind2", last.cti,
                                   true_for=proved_for(k2_users))
                    k2_users += 1
                    k2_lustre = None
                    k2_program()
                    continue
                if o.status in ("valid", "invalid"):
                    o.method = kind2_method(o.result)
                    final, named = None, None
                    if certify and o.status == "valid":
                        o.certificate = {"kind": "proof",
                                         "derivation": _kind2_proof(o, k2_users, ghost, k2_with)}
                    if o.status == "invalid" and o.result.counterexample:
                        o = _with_kind2_trace(o, o.result.counterexample,
                                              invs.checks_for(k2_users), program, certify,
                                              free_solvers)
                    if o.status == "invalid" and dual:
                        # without the lemmas, which BMC cannot prove: Kind 2 then stops at
                        # the counterexample instead of the time limit
                        bare = lustre_for(program, prop, k2_users, mode, expand,
                                          lemmas=False, ghost_sums=ghost)
                        final, named = _final_state(o, bare, b, deadline,
                                                    System.make(program, k2_users))
                    cti = o.cti or last.cti
                    o = scoped(o, k2_users, final=final, participants=named)
                    if o.status == "invalid" and last.true_for:
                        o.scope += f"; true {last.true_for}"   # the proofs with fewer users
                    if o.status in ("valid", "invalid"):
                        return o
                    # it does not extend, and BMC would find it again: go on without Kind 2
                    o.cti, o.true_for, last, kind2_open = cti, last.true_for, o, False
                    continue
                if o.memory_killed and engines is None:
                    engines = LIGHT_ENGINES
                if last.true_for:
                    # the proofs with fewer users are kept; this run is in the scope
                    up_to = o.result.true_up_to if o.result else None
                    k2_note = (f"with {_n(k2_users)}: " + ("no verdict" if up_to is None
                               else f"true up to {up_to} steps"))
                    continue
                o.method, o.cti = "kind2", last.cti
                last = o
        yield                               # the end of a round: the other sides go on
        budget *= 2


# with --certificate: at most this long for the refutation of a counterexample at its final
# state (`_refutation`), also after the time limit of the property, since the certificate is
# then required
CERTIFY_SECONDS = 60.0


def _refutation(program: S.Program, checks: Checks, prop: S.Property, st, budget: float,
                hint: str = "", lustre: Optional[str] = None,
                solvers_: Optional[Tuple[str, ...]] = None) -> dict:
    """The refutation of `prop` at the reachable state st of the system of `checks`, for a
    counterexample certificate (CERTIFICATES.md, Def. 3.1, item 6): {"method": m} with m
    "enumeration" or "split" (the checker runs them again), or "kind2" or "z3", with the
    solver and the values of the universal variables of the check ("universals") when the
    solver gives them; "none" if no method decides within `budget`; "holds" if one finds the
    property true there (then the counterexample is not one: an error of the tool).

    `hint`, the solver label of the exact check that refuted the property (`exact` in
    `_rounds`), gives the method: the enumeration and the split are not run again; z3 and
    Kind 2 are, once, for the values of the universal variables (the exact checks do not
    ask for them: most of their states satisfy the property). Without a hint (Kind 2 on the
    transition system, `reach`), the methods in the order of `exact`; `lustre` is the program
    of `Checks.concrete_check` at st, if already made."""
    end = time.time() + budget
    base = hint.split("+")[0]
    if base == "enumeration":
        return {"method": "enumeration"}
    if base == SPLIT_SOLVER:
        return {"method": "split"}
    system, literal = checks.enc.system, None
    enum_formula = enumeration.prepare(program, prop)
    order = (["z3"] if base == DIRECT_SOLVER else ["kind2"] if base else []) \
        + ["enumeration", "split", "z3", "kind2"]
    for method in dict.fromkeys(order):
        left = end - time.time()
        if left <= 0.5:
            break
        r: Optional[bool] = None
        if method == "enumeration":
            if enum_formula is None:
                continue
            r, _ = enumeration.evaluate(enum_formula, system, st,
                                        deadline=time.time() + left / 2)
        elif method == "split":
            if not (SPLIT and enum_formula is None and _has_method_variable(prop.formula)):
                continue
            r = Splitter(checks).check(prop, st, left / 2)
            if r is False:
                return {"method": "split"}
        elif method == "z3":
            literal = literal or state_literal(st, system, checks.enc)
            try:
                [query] = checks.direct_queries([checks.concrete_goal(prop, literal)],
                                                free_state=False)
            except (direct.NotApplicable, RecursionError):
                continue
            answer = query.run(left / 2)
            if answer.status == "invalid":
                return {"method": "z3", "solver": DIRECT_SOLVER,
                        "universals": {k: certificate.value_json(v)
                                       for k, v in answer.values.items()}}
            r = True if answer.status == "valid" else None
        else:
            if lustre is None:
                literal = literal or state_literal(st, system, checks.enc)
                lustre = checks.concrete_check(prop, literal)
            status, res, s, _ = _free_run_cex(lustre, prop.name, left, solvers_)
            if status == "invalid":
                inputs = _stream_inputs(res.counterexample if res else None)
                return {"method": "kind2", "solver": s,
                        "universals": {k: certificate.value_json(v)
                                       for k, v in inputs.items()}}
            r = True if status == "valid" else None
        if r is False:
            return {"method": method}
        if r is True:
            return {"method": "holds", "by": method}
    return {"method": "none"}


def _with_kind2_trace(o: Outcome, cex: list, checks: Checks, program: S.Program,
                      certify: bool, solvers_: Optional[Tuple[str, ...]] = None) -> Outcome:
    """`o`, a counterexample of Kind 2 on a transition system of `checks` (`kind2-*`,
    `reach`), with its trace as transactions and its initial state (printed), and with
    `certify` its certificate: the trace replayed by the reference interpreter, which must
    reach the final state of Kind 2 (`kind2_matches`), and the refutation of the property
    there (`_refutation`)."""
    system = checks.enc.system
    try:
        st0, txs = certificate.kind2_trace(cex, system)
    except ValueError as e:
        if certify:
            o.certificate = {"kind": "none", "note": f"no trace in the counterexample: {e}"}
        return o
    o.trace = "; ".join(certificate.describe_tx(tx) for tx in txs)
    o.initial = certificate.initial_json(st0, system)
    if certify:
        cert = certificate.counterexample(system, st0, txs, o.method or "kind2")
        final = certificate.replay(system, st0, txs)[-1]
        cert["kind2_matches"] = certificate.same_state(final,
                                                       certificate.kind2_final(cex, system))
        cert["refutation"] = _refutation(program, checks, o.prop, final, CERTIFY_SECONDS,
                                         solvers_=solvers_)
        o.certificate = cert
    return o


def _participants(counterexample: list, system: System) -> set:
    """The users named by the transactions of a counterexample of the transition system:
    at each step but the last (whose transaction is not taken), the sender, the called
    address and the address arguments of the procedure called."""
    t: Dict[str, Dict[int, object]] = {}
    last = 0
    for block in counterexample or []:
        for stream in block.get("streams", []):
            values = dict((int(k), v) for k, v in stream.get("instantValues", []))
            last = max([last] + list(values))
            if stream["name"].startswith("t."):
                t[stream["name"][2:]] = values
    procs = {proc_const(c.name, p.name): (c, p) for c, p in system.methods}
    out = set()
    for i in range(last):
        named = [t.get("sender", {}).get(i), t.get("cx", {}).get(i)]
        c, p = procs.get(t.get("fx", {}).get(i), (None, None))
        if p is not None:
            named += [t.get(param_var(c.name, p.name, x.name), {}).get(i)
                      for x in p.params if x.type == S.ADDRESS]
        out |= {python_value(v) for v in named if isinstance(v, str)}
    return out


def _final_state(o: Outcome, lustre: str, budget: float, deadline: Optional[float],
                 system: System) -> Tuple[Optional[Dict[str, object]], Optional[set]]:
    """The final state of the counterexample of a refuted property (Kind 2 on the transition
    system), by path, and the users its transactions name: from its counterexample if it
    has one, else from a run of BMC with counterexamples (z3, with the budget, but at least
    CONFIRM_SECONDS, also after the deadline); None if there is none."""
    cex = o.result.counterexample if o.result else None
    if not cex:
        left = None if deadline is None else deadline - time.time()
        out = kind2.run(lustre, max(budget if left is None else min(budget, left),
                                    CONFIRM_SECONDS),
                        solver="z3", extra_args=["--enable", "BMC"], cex=True)
        res = next((p for p in out.properties if p.name == o.prop.name), None)
        cex = res.counterexample if res and res.status == "invalid" else None
    return (final_values(cex), _participants(cex, system)) if cex else (None, None)


def _n(users: int) -> str:
    return f"{users} user" if users == 1 else f"{users} users"


def _entry(context: dict, program: S.Program, n_users: int, mode: str, expand,
           invgen: bool, user_invariants: bool, ghost_sums: bool = False) -> "_Invariants":
    """The invariants of `program` in `context` (created on first use; from the progress of
    the same Houdini in another process, if `resume_houdini` stored one)."""
    key = (id(program), n_users, mode, tuple(expand), invgen, user_invariants, ghost_sums)
    if key not in context:
        stored = context.pop((STORED, key), None)
        invs = _Invariants.make(program, n_users, mode, expand, invgen, user_invariants,
                                ghost_sums, names=None if stored is None else stored[6])
        if stored is not None:
            invs.resume(stored)
        invs.key = key
        context[key] = invs
    return context[key]


def _houdini_pass(invs: "_Invariants", budget: float,
                  publish: Optional[Callable[[dict], None]] = None) -> None:
    """A pass of Houdini (`_Invariants.attempt`). In a worker of `parallel.py` (`publish`), its
    progress, if the pass went further, goes to the coordinator: it outlives the worker (stopped
    at the verdict of another one), for the workers forked later and the next properties of the
    file (`resume_houdini`)."""
    before = _rank(invs.progress())
    invs.attempt(budget)
    if publish is not None and invs.key is not None:
        p = invs.progress()
        if _rank(p) > before:
            publish({"houdini": {invs.key: p}})


def effective_users(context: dict, program: S.Program, n_users: int, mode: str, expand,
                    invgen: bool, user_invariants: bool,
                    prop: Optional[S.Property] = None) -> Tuple[int, bool, Cutoff]:
    """Parameterized mode: a number of users c, whether sums are state variables, and the
    cutoffs of the checks on free values (`Checks.cutoff`, with all the templates of `invgen`
    and the invariants of the file as candidates: those that survive give smaller cutoffs).
    c is the cutoff of the steps of Houdini c_H or, for `prop`, max(c_H, its cutoff c_R).
    If c <= n_users: c, with sums as state variables; otherwise (or without a cutoff):
    n_users, as without parameterized mode."""
    cut = cutoff_of(context, program, mode, expand, invgen, user_invariants)
    c = cut.steps if prop is None else cut.of_property(prop.name)
    if c is None or n_users < c:
        return n_users, False, cut
    return c, True, cut


def cutoff_of(context: dict, program: S.Program, mode: str, expand, invgen: bool,
              user_invariants: bool) -> Cutoff:
    """The cutoffs of the checks of `program` on free values (`effective_users`), computed once
    per run (in `context`)."""
    key = ("cutoff", id(program), invgen, user_invariants)
    if key not in context:
        templates = invariant_templates(program) if invgen else []
        extended = S.Program(program.contracts,
                             _declared(program, user_invariants) + tuple(templates),
                             program.balance_type)
        # every property, also the lemmas and the invariants, which can be checked by name
        checks = Checks(extended, 1, mode, expand, ghost_sums=True)
        context[key] = checks.cutoff(list(program.properties))
        context[("cutoff checks",) + key[1:]] = checks
    return context[key]


def _with_candidates(program: S.Program, user_invariants: bool) -> Tuple[S.Property, ...]:
    """The properties of `program`; without `user_invariants`, its invariants as properties,
    which are then no candidates of Houdini, but still in the program of the encoder (their
    sums have state variables, in parameterized mode)."""
    return tuple(r if user_invariants or not r.invariant else replace(r, invariant=False)
                 for r in program.properties)


def _declared(program: S.Program, user_invariants: bool) -> Tuple[S.Property, ...]:
    """`_with_candidates`, and the unguarded variants of the declared invariants
    (`invariants.unguarded_variants`), which are candidates of Houdini too."""
    out = _with_candidates(program, user_invariants)
    return out + unguarded_variants(out, program.contracts)


def prove_invariants(program: S.Program, n_users: Users, timeout: Optional[float],
                     context: dict, mode: str = DEFAULT_MODE, expand=DEFAULT_EXPAND,
                     invgen: bool = True, user_invariants: bool = True,
                     parameterized: bool = False,
                     users_mode: Optional[str] = None) -> List["_Invariants"]:
    """The invariant phase of a file, before its properties, with its own time limit (None: no
    limit): candidates (declared and generated) and Houdini, in passes with doubling
    budgets, until the inductive subset is found. The properties of the file then use it through
    `context`; if the phase does not finish, `verify` goes on with it in its rounds. Without
    a separate phase, Houdini shared the time of each property with the other tasks, and on the
    lending protocol it did not finish within the 11 properties of 60 s.

    One Houdini for each number of users of the users mode (`users_mode_of`), its passes in
    turn, parameterized first: exact, n users; parameterized, the cutoff of the steps c_H if
    at most n (`effective_users`), else n; combined, both (the cutoff if at most n); ANY, the
    cutoff and 1, ..., c_H - 1 users (1 without a cutoff; `verify` makes the others)."""
    users_mode = users_mode_of(users_mode, parameterized)
    entries: List[_Invariants] = []

    def add(users: int, ghost: bool, cut: Optional[Cutoff] = None):
        invs = _entry(context, program, users, mode, expand, invgen, user_invariants, ghost)
        invs.cutoff = cut
        entries.append(invs)

    if users_mode == "exact" and n_users != ANY:
        add(n_users, False)
    else:
        cut = cutoff_of(context, program, mode, expand, invgen, user_invariants)
        c = cut.steps
        ghost = (c is not None and users_mode != "exact"
                 and (n_users == ANY or c <= n_users))
        if ghost:
            add(c, True, cut)
        if n_users == ANY:
            for m in range(1, c if ghost else 2):
                add(m, False)
        elif users_mode == "combined" or not ghost:
            add(n_users, False, None if ghost or users_mode == "combined" else cut)
    deadline = time.time() + timeout if timeout else None
    b = FIRST_BUDGET
    pending = list(entries)
    saved, lustre_subst.DEADLINE = lustre_subst.DEADLINE, deadline
    try:
        while pending:
            for invs in pending:
                left = None if deadline is None else deadline - time.time()
                if left is not None and left <= 1:
                    return entries
                invs.attempt(b if left is None else min(b, left))
            pending = [invs for invs in pending if invs.proved is None]
            b *= 2
    except EncodingTimeout:
        pass                    # the phase did not end: the rounds of the properties go on
    finally:
        lustre_subst.DEADLINE = saved
    return entries


def kind2_search(prop: S.Property, lustre: str, timeout: Optional[float],
                 extra_args: Optional[List[str]] = None, solver: str = "auto",
                 cex: bool = False, stop: Optional[Callable[[], bool]] = None,
                 order: Optional[Tuple[str, ...]] = None) -> Outcome:
    """Kind 2 on the transition system. Solver "auto" runs Kind 2 with the solvers of `order`
    (`solvers.Strategy.auto_order`; default AUTO_ORDER) in turn, each but the last for at
    most half of the time left (without a time limit, only the first). A run shorter than
    `_kind2_floor` is not started (its solver gets the time instead, or none). With `stop`
    (`kind2.run`), the search ends when it returns true, without a verdict
    (`Outcome.stopped`)."""
    solvers = list(order or AUTO_ORDER) if solver == "auto" else [solver]
    if timeout is None:
        solvers = solvers[:1]
    outcome, killed = None, False
    deadline = time.time() + timeout if timeout else None
    for i, s in enumerate(solvers):
        if deadline is None:
            budget = None
        else:
            left = deadline - time.time()
            floor = _kind2_floor(lustre)
            if left < floor:
                break
            budget = max(left / 2 if i < len(solvers) - 1 else left, 1, floor)
        out = kind2.run(lustre, budget, extra_args=extra_args, solver=s, cex=cex, stop=stop)
        killed = killed or out.memory_killed
        result = next((p for p in out.properties if p.name == prop.name), None)
        if out.stopped and (result is None or result.status not in ("valid", "invalid")):
            outcome = Outcome(prop, kind2.PropertyResult(prop.name, "unknown"), out.errors, s,
                              "kind2")
            outcome.stopped = True
            break
        if result is None and (out.timed_out or out.memory_killed):
            # Kind 2 stopped at a limit before reporting on the property (e.g. at its time
            # limit while parsing a large program): no verdict, not an error
            result = kind2.PropertyResult(prop.name, "unknown")
        outcome = Outcome(prop, result, out.errors, s, kind2_method(result))
        if outcome.status in ("valid", "invalid"):
            break
    if outcome is None:
        outcome = Outcome(prop, kind2.PropertyResult(prop.name, "unknown"), [], "", "kind2")
    outcome.memory_killed = killed
    return outcome


def kind2_method(result: Optional[kind2.PropertyResult]) -> str:
    """The method of a verdict of Kind 2, with the engine that found it: "kind2-BMC",
    "kind2-IND", "kind2-IND2", "kind2-IC3IA", ... (Kind 2's abbreviations, in capitals); "kind2"
    without a verdict or an engine."""
    if result is None or result.status not in ("valid", "invalid") or not result.engine:
        return "kind2"
    return "kind2-" + "".join(ch if ch.isalnum() else "_" for ch in result.engine).upper()


def is_nonlinear(program: S.Program) -> bool:
    """Whether a contract multiplies two non-constant terms or divides by one."""
    def constant(e):
        return isinstance(e, (S.IntLit, S.RealLit)) or (
            isinstance(e, S.ToReal) and constant(e.arg))

    def visit(x) -> bool:
        if isinstance(x, S.BinOp) and (
                (x.op == "*" and not constant(x.left) and not constant(x.right))
                or (x.op in ("/", "%") and not constant(x.right))):
            return True
        if isinstance(x, tuple):
            return any(visit(y) for y in x)
        if hasattr(x, "__dataclass_fields__"):
            return any(visit(getattr(x, n)) for n in x.__dataclass_fields__)
        return False
    return visit(program.contracts)


def _valid(prop: S.Property, method: str, elapsed: float, solver: str = "") -> Outcome:
    return Outcome(prop, kind2.PropertyResult(prop.name, "valid", None, method, elapsed), [],
                   solver, method)


def uses_reals(program: S.Program) -> bool:
    """Whether a program has real numbers: real balances, or a real type or literal anywhere
    in its contracts or properties (the strategy of its solvers, `solvers.plan`)."""
    key = id(program)
    if key not in _REALS or _REALS[key][0] is not program:
        def visit(x) -> bool:
            if x == S.REAL or isinstance(x, S.RealLit):
                return True
            if isinstance(x, tuple):
                return any(visit(y) for y in x)
            if hasattr(x, "__dataclass_fields__"):
                return any(visit(getattr(x, n)) for n in x.__dataclass_fields__)
            return False
        _REALS[key] = (program, program.balance_type == S.REAL
                       or visit((program.contracts, program.properties)))
    return _REALS[key][1]


_REALS: Dict[int, Tuple[S.Program, bool]] = {}


def _strategy(program: S.Program) -> solvers.Strategy:
    """The solvers of each kind of check on `program` (`solvers.strategy`)."""
    return solvers.strategy(uses_reals(program))


def _solvers_for(lustre: str, names: Tuple[str, ...]) -> Tuple[str, ...]:
    """The solvers of a check on free values of `lustre`: `names`, but on an input above
    `ADAPTER_MAX_MB` each adapter is replaced by Kind 2's own z3, and cvc5 follows if no cvc5
    is in the list and cvc5 is a solver of the run (so the lists "adapter:...",
    "cvc5-mbqi,adapter:..." become "z3,cvc5", "cvc5-mbqi,z3")."""
    if (not ADAPTER_MAX_MB or len(lustre) <= ADAPTER_MAX_MB * 1e6
            or not any(s.startswith("adapter:") for s in names)):
        return names
    out: List[str] = []
    for s in names:
        s = "z3" if s.startswith("adapter:") else s
        if s not in out:
            out.append(s)
    if not any(s.startswith("cvc5") for s in out) and "cvc5" in solvers.current().listed:
        out.append("cvc5")
    return tuple(out)


def _free_run(lustre: str, names: List[str], budget: float,
              solvers: Optional[Tuple[str, ...]] = None):
    """A check on free values, with properties `names` (the cases of a property), with
    `solvers` in turn (default `FREE_SOLVERS`; 3/4 of the budget for the first, which
    usually decides or gives up fast, the rest for the second). Returns ("valid" if all
    cases are valid, "invalid" if one is, else "unknown"; the refuted case; the solver)."""
    solvers = _solvers_for(lustre, solvers or FREE_SOLVERS)
    deadline = time.time() + budget
    valid: set = set()
    floor = _kind2_floor(lustre)
    for i, s in enumerate(solvers):
        left = deadline - time.time()
        if left < floor:
            break
        b = max(left * 3 / 4 if i < len(solvers) - 1 else left, 1, floor)
        out = kind2.run(lustre, b, solver=s, extra_args=LIGHT_ENGINES)
        for p in out.properties:
            if p.name in names and p.status == "invalid":
                return "invalid", p.name, s
            if p.status == "valid":
                valid.add(p.name)
        if valid >= set(names):
            return "valid", None, s
    return "unknown", None, ""


KIND2_SECONDS_PER_MB = 1.0          # `_kind2_floor`


def _kind2_floor(lustre: str) -> float:
    """The least time worth a run of Kind 2 on `lustre`: on programs of 3.5-8.5 MB with
    existentials over methods (lending, 2026-10-25), it needed at least 1.5 s per MB for any
    answer, and its runs of 1-3 s (the second solver of `_free_run` in the first rounds) gave
    none. Also at least the floor learned from earlier runs that ended in the front end
    (`kind2.front_end_floor`)."""
    return max(len(lustre) / 1e6 * KIND2_SECONDS_PER_MB, kind2.front_end_floor(lustre))


def _repeated(search: Callable, fuzzer: Fuzzer, end: float):
    """The candidates of `search(fuzzer, seconds)` (a few per call), called again until `end`
    or until a call gives none. The time a caller spends on a candidate counts: each call gets
    3/4 of the time left, so that some is left for the checks of its candidates."""
    while time.time() < end - 1:
        found = search(fuzzer, (end - time.time()) * 3 / 4)
        if not found:
            return
        yield from found


# at most for the exact check of a state of the search towards the premise on a real program
# (`premise_state`): on lending_amm_real_v2, z3 decided its counterexamples in 0.5 s, and most
# other states stayed undecided after 5 s (2026-12-16)
PREMISE_EXACT_SECONDS = 1.5
# the exact checks by splitting the finite quantifiers (`split.py`); KINDHML_SPLIT=0 turns
# them off
SPLIT = os.environ.get("KINDHML_SPLIT", "1") != "0"
SPLIT_SOLVER = "z3/nlqsat/split"
SPLIT_PRIOR = 1 / 8                 # the part of the split before it decides a state
DIRECT_SOLVER = "z3/nlqsat"         # the solver of the checks of `direct.py`
DIRECT_EXACT_SECONDS = 5.0          # at most for an exact check at a concrete state by z3


@dataclass
class _DirectCases:
    """The cases of a check on a free state for z3 directly (`direct.py`), and those proved."""
    names: List[str]
    queries: List[direct.Query]
    proved: set
    start: int = -1                 # the rounds so far: the rotation of the open cases


def _direct_check(checks: Checks, prop: S.Property, premises: List[str], witnesses: list,
                  budget: float, cache: Dict[tuple, Optional[_DirectCases]], key: tuple):
    """The check on a free state of `Checks.property_check`, split into cases, by z3 directly
    (`direct.py`), within `budget` seconds shared by the cases still open: the cases proved
    are kept in `cache` (under `key`) for the next rounds. Returns (status, the case refuted,
    the solver, the answer of z3, with the model of the negation): "valid" when every case is
    proved, "invalid" when one is refuted, "unknown", or "inapplicable" if the check is outside
    the fragment of `direct.py` (Kind 2 then checks it). A formula too deep for the recursion
    of the translation counts as outside."""
    if key not in cache:
        try:
            names, parts = checks.property_goals(prop, premises, True, witnesses)
            cache[key] = _DirectCases(names, checks.direct_queries(parts), set())
        except (direct.NotApplicable, RecursionError):
            cache[key] = None
    cases = cache[key]
    if cases is None:
        return "inapplicable", None, "", None
    deadline = time.time() + budget
    todo = [(n, q) for n, q in zip(cases.names, cases.queries) if n not in cases.proved]
    # each round starts one case later, so that the same undecided cases do not always take
    # the time first (on amm_real_v4 Sandwich_slippage, the refuted case was found or not
    # depending on the time the cases before it took)
    cases.start += 1
    if todo:
        r = cases.start % len(todo)
        todo = todo[r:] + todo[:r]
    for k, (n, q) in enumerate(todo):
        left = deadline - time.time()
        if left <= 0.5:
            break
        answer = q.run(left / (len(todo) - k))
        if answer.status == "valid":
            cases.proved.add(n)
        elif answer.status == "invalid":
            return "invalid", n, DIRECT_SOLVER, answer
    if len(cases.proved) == len(cases.names):
        return "valid", None, DIRECT_SOLVER, None
    return "unknown", None, "", None


def _direct_concrete(checks: Checks, prop: S.Property, literal: L.LExpr, budget: float):
    """The exact check of `Checks.concrete_check` by z3 directly: (status, solver), the status
    "invalid" if the property is false at the state, or "inapplicable"."""
    try:
        [query] = checks.direct_queries([checks.concrete_goal(prop, literal)],
                                        free_state=False)
    except (direct.NotApplicable, RecursionError):
        return "inapplicable", ""
    return query.run(budget).status, DIRECT_SOLVER


def _stream_inputs(counterexample: Optional[list]) -> Dict[str, object]:
    """The values of the inputs q_... (the universal variables of the check) at step 0 of a
    Kind 2 counterexample (JSON), as values of the reference interpreter."""
    out: Dict[str, object] = {}
    for block in counterexample or []:
        for stream in block.get("streams", []):
            if stream["name"].startswith("q_"):
                values = dict((int(k), v) for k, v in stream.get("instantValues", []))
                if 0 in values:
                    out[stream["name"]] = python_value(values[0])
    return out


def _input_values(model: Optional[Dict[str, object]]) -> Dict[str, list]:
    """The numbers of `_inputs`, by the name of their variable in the property (q_x_3 is x),
    for the guided fuzzer (`Fuzzer.guided`): its bounded evaluation tries them first. Names
    are fresh in a check, so a variable may have several values."""
    out: Dict[str, list] = {}
    for name, v in sorted((model or {}).items()):
        if name.startswith("q_") and isinstance(v, (int, Fraction)) and not isinstance(v, bool):
            out.setdefault(name[2:].rsplit("_", 1)[0], []).append(v)
    return out


def _inputs(model: Optional[Dict[str, object]]) -> str:
    """The values of the universal variables in a model of `_direct_check` (the inputs of
    the check, e.g. q_x_3 for a variable x), for the description of a counterexample to
    induction."""
    if not model:
        return ""
    shown = []
    for name, v in sorted(model.items()):
        if name.startswith("q_"):
            base = name[2:].rsplit("_", 1)[0]
            text = str(v) if not isinstance(v, Fraction) or v.denominator != 1 \
                else str(v.numerator)
            shown.append(f"{base} = {text}")
    return f"; with {', '.join(shown)}" if shown else ""


def _free_run_cex(lustre: str, name: str, budget: float,
                  solvers: Optional[Tuple[str, ...]] = None):
    """A check on free values with one property, with `solvers` (default `FREE_SOLVERS`;
    3/4 of the budget for the first): (status, the property's result with its counterexample,
    solver, whether the memory limit killed a process)."""
    solvers = _solvers_for(lustre, solvers or FREE_SOLVERS)
    deadline = time.time() + budget
    status, res, used, killed = "unknown", None, "", False
    floor = _kind2_floor(lustre)
    for i, s in enumerate(solvers):
        left = deadline - time.time()
        if left < floor:
            break
        b = max(left * 3 / 4 if i < len(solvers) - 1 else left, 1, floor)
        out = kind2.run(lustre, b, solver=s, extra_args=LIGHT_ENGINES, cex=True)
        killed = killed or out.memory_killed
        res = next((p for p in out.properties if p.name == name), None)
        status, used = (res.status if res else "unknown"), s
        if status in ("valid", "invalid"):
            break
    return status, res, used, killed


def _free_run_all(lustre: str, budget: float, solvers: Optional[Tuple[str, ...]] = None):
    """A check on free values with several properties, with `solvers` (default
    `FREE_SOLVERS`): (the decided ones, by name; whether the memory limit killed a
    process)."""
    solvers = _solvers_for(lustre, solvers or FREE_SOLVERS)
    deadline = time.time() + budget
    decided: Dict[str, str] = {}
    names: set = set()
    killed = False
    for i, s in enumerate(solvers):
        left = deadline - time.time()
        b = max(left * 3 / 4 if i < len(solvers) - 1 else left, 1)
        out = kind2.run(lustre, b, solver=s, extra_args=LIGHT_ENGINES)
        killed = killed or out.memory_killed
        names |= {p.name for p in out.properties}
        for p in out.properties:
            if p.status in ("valid", "invalid"):
                decided.setdefault(p.name, p.status)
        if names and names <= set(decided):
            break
    return decided, killed


class _Invariants:
    """The candidate invariants of a program and, once known, the largest inductive subset
    found by Houdini (`proved`); `dropped` maps a refuted candidate to the failed check."""

    def __init__(self, checks: Checks, generated: Optional[set] = None):
        self.checks = checks
        self.generated = generated or set()     # names of the generated candidates
        self.keys: Dict[str, tuple] = {}        # their template keys (invgen.minimize)
        self.fuzzer = Fuzzer(checks.enc.system)
        self.cutoff: Optional[Cutoff] = None       # parameterized mode (`effective_users`)
        self.key: Optional[tuple] = None            # its key in the context (`_entry`)
        self.parameterized = checks.enc.system.ghost_sums
        size = checks.enc.system.n_users
        self._checks: Dict[int, Checks] = {size: checks}   # the checks for other numbers
        self._fuzzers: Dict[int, Fuzzer] = {size: self.fuzzer}     # of users
        self.candidates = [n for n in checks.candidates if n not in checks.axioms]
        self.proved: Optional[List[str]] = None if self.candidates else list(checks.axioms)
        # once proved: in parameterized mode, the proved invariants hold for every number of
        # users >= users (the largest cutoff of the steps); otherwise, for n_users
        self.users: Optional[int] = None if self.candidates else self._proved_users([])
        self.dropped: Dict[str, str] = {}
        self.solvers: Tuple[str, ...] = HOUDINI_SOLVERS     # of its passes (`make`)
        # for the current candidates: the step programs (one per procedure), and the
        # procedures whose step is proved
        self._for: Optional[List[str]] = None
        self._programs: List[tuple] = []
        self._done: set = set()
        # the unguarded variants whose initiation is proved (`_initiate`)
        self._initial: set = set()

    def progress(self) -> tuple:
        """The state of Houdini (`attempt`), without its programs: picklable. Its item 6,
        the names of the generated candidates, lets another process build the same entry
        (`_entry`); item 7: the unguarded variants whose initiation is proved."""
        return (self.candidates, self.dropped, self.proved, self.users, self._for, self._done,
                sorted(self.generated), sorted(self._initial))

    def same_candidates(self, progress: tuple) -> bool:
        """Whether `progress` is of a Houdini with the same candidates as this one."""
        return set(progress[6]) == self.generated

    def resume(self, progress: tuple):
        """Houdini from the `progress` of a copy, which went further: its step programs are
        made again, if they are for other candidates."""
        self.candidates, self.dropped, self.proved, self.users, names, self._done = progress[:6]
        self._initial = set(progress[7]) if len(progress) > 7 else set()
        if self.proved is not None:
            # finished: no step programs (their encoding takes seconds on the lending files)
            self._for, self._programs = None, []
        elif names != self._for:
            self._for = names
            self._programs = self._steps(names) if names is not None else []

    def checks_for(self, n_users: int) -> Checks:
        """The checks of the same candidates with `n_users` users."""
        if n_users not in self._checks:
            c = self.checks
            self._checks[n_users] = Checks(c.program, n_users, c.mode, c.expand,
                                           c.enc.system.ghost_sums)
        return self._checks[n_users]

    def fuzzer_for(self, n_users: int) -> Fuzzer:
        if n_users not in self._fuzzers:
            self._fuzzers[n_users] = Fuzzer(self.checks_for(n_users).enc.system)
        return self._fuzzers[n_users]

    def _steps(self, names: List[str]) -> List[tuple]:
        """The step programs of Houdini for the candidates `names`, one per procedure, with
        their checks: in parameterized mode, each with the cutoff of its step for these
        candidates (`Checks.step_count`)."""
        if not self.parameterized:
            return [(lus, c, p, self.checks) for lus, c, p in self.checks.step_conj_checks(names)]
        out = []
        for c, p in self.checks.enc.system.methods:
            checks = self.checks_for(max(1, self.checks.step_count(names, c, p)))
            out += [(lus, c, p, checks)
                    for lus, c, p in checks.step_conj_checks(names, only=(c, p))]
        return out

    def _proved_users(self, programs: List[tuple]) -> int:
        if not self.parameterized:
            return self.checks.enc.system.n_users
        return max([1] + [checks.enc.system.n_users for *_, checks in programs]
                   + [self._initiation_users(n) for n in self.candidates
                      if n.endswith(UNGUARDED)])

    def _initiation_users(self, name: str) -> int:
        """The users of the initiation check of an unguarded variant: in parameterized mode,
        its cutoff (`Checks.initiation_count`)."""
        if not self.parameterized:
            return self.checks.enc.system.n_users
        return max(1, self.checks.initiation_count(name))

    def _initiate(self, deadline: float, budget: float) -> Tuple[Dict[str, str], bool]:
        """The initiation of the unguarded variants not yet proved initial
        (`Checks.initiation_check`), in one Kind 2 run per number of users: those proved
        join `_initial`; returns the refuted ones (also those undecided after
        DECLARED_STUCK_AFTER seconds, as the steps of declared candidates), and whether the
        memory limit killed a run. The others are checked again in the next pass."""
        groups: Dict[int, List[str]] = {}
        for n in self.candidates:
            if n.endswith(UNGUARDED) and n not in self._initial:
                groups.setdefault(self._initiation_users(n), []).append(n)
        refuted: Dict[str, str] = {}
        for users, names in sorted(groups.items()):
            left = deadline - time.time()
            if left <= 1:
                break
            given = min(left, budget)
            lus, about = self.checks_for(users).initiation_check(names)
            decided, killed = _free_run_all(lus, given, self.solvers)
            if killed:
                return refuted, True
            for q, n in about.items():
                if decided.get(q) == "valid":
                    self._initial.add(n)
                elif decided.get(q) == "invalid":
                    refuted[n] = "initiation"
                elif given >= DECLARED_STUCK_AFTER:
                    refuted[n] = "initiation (undecided)"
        return refuted, False

    @staticmethod
    def make(program: S.Program, n_users: int, mode: str, expand, invgen: bool = True,
             user_invariants: bool = True, ghost_sums: bool = False,
             names: Optional[List[str]] = None) -> "_Invariants":
        """The candidates: the invariants of the file (if `user_invariants`) and, with
        `invgen`, the generated ones that hold in the reachable states of the fuzzer; or,
        given their `names` (the progress of the same Houdini in another process), those
        generated ones, without the fuzzer, whose random states may differ from run to run."""
        generated: List[S.Property] = []
        keys: Dict[str, tuple] = {}
        if names is not None:
            if invgen:
                generated, keys = templates_named(program, names)
        elif invgen:
            generated, _, keys = generate_invariants(
                program, Fuzzer(System.make(program, n_users)), INVGEN_SECONDS)
        extended = S.Program(program.contracts,
                             _declared(program, user_invariants) + tuple(generated),
                             program.balance_type)
        invs = _Invariants(Checks(extended, n_users, mode, expand, ghost_sums),
                           {r.name for r in generated})
        invs.keys = {r.name: keys[r.name] for r in generated}
        invs.solvers = _strategy(program).houdini
        return invs

    def assumed(self) -> List[str]:
        """The proved invariants that the checks of the properties assume: all of them, but the
        generated ones implied by other proved ones (`invgen.minimize`); fewer, stronger
        premises are faster for the solvers."""
        proved = self.proved or []
        gen = [n for n in proved if n in self.keys]
        kept = set(minimize_invariants([self.keys[n] for n in gen]))
        # a declared invariant is implied by its unguarded variant, if proved
        return [n for n in proved if (n not in self.keys or self.keys[n] in kept)
                and n + UNGUARDED not in proved]

    def holds(self, name: str) -> bool:
        """Whether the candidate `name` is proved, or its unguarded variant, which implies it
        (Houdini has ended)."""
        proved = self.proved or []
        return name in proved or name + UNGUARDED in proved

    def attempt(self, budget: float):
        """A Houdini pass within `budget`, which goes on from the previous one.

        Initiation holds trivially: candidates are required where the contracts of their
        guard are constructed, and none is in the initial states; the constructor's step
        establishes them. The unguarded variants of the declared invariants
        (`invariants.unguarded_variants`) have no guard: their initiation is checked first
        (`_initiate`), and Houdini ends only when it is proved for all those left. For each
        procedure not yet done, the conjunction step (`step_conj_checks`)
        gets the time left, at most `budget` (z3 3/4, cvc5 the rest; a program starts only
        with more than 1 s left, as the checks of `verify`):
        * valid: the procedure is done for the current candidates;
        * invalid: the candidates false after the call of its counterexample are refuted;
        * otherwise, or if the counterexample identifies none, the step is checked with one
          property per candidate (`step_check`): the refuted ones are refuted, and generated
          candidates still undecided after at least STUCK_AFTER seconds are dropped, and
          so are those of the file after DECLARED_STUCK_AFTER seconds (generated candidates
          are best effort; those of the user wait for more time, but not forever, so that
          Houdini ends).
        The candidates refuted in a pass are dropped together (a candidate not inductive
        relative to the current candidates is not inductive relative to fewer), and the
        procedures are checked again; `proved` (with the axioms) is set when all are done."""
        deadline = time.time() + budget
        initial, killed = self._initiate(deadline, budget)
        if initial:
            self.dropped.update(initial)
            self.candidates = [n for n in self.candidates if n not in initial]
        if killed:
            return
        while True:
            names = self.candidates
            if not names:
                self.proved = list(self.checks.axioms)
                self.users = self._proved_users([])
                return
            if self._for != names:
                self._for, self._done = list(names), set()
                self._programs = self._steps(names)
            refuted: Dict[str, str] = {}
            killed = False
            for i, (lus, c, p, checks) in enumerate(self._programs):
                if i in self._done:
                    continue
                left = deadline - time.time()
                if left <= 1:
                    break
                given = min(left, budget)
                status, res, solver, killed = _free_run_cex(lus, "step", given,
                                                            self.solvers)
                if status == "valid":
                    self._done.add(i)
                    continue
                found = set()
                if status == "invalid" and res is not None:
                    found = checks.refuted_after(res.counterexample, names, c, p)
                if found:
                    refuted.update({n: f"inductive step ({p.name})" for n in found})
                    continue
                if killed:
                    # the memory limit killed a run: it says nothing about the candidates
                    # (under memory pressure, all the AMM candidates were dropped as
                    # undecided); stop the pass, a later one tries again
                    break
                # localise with one property per candidate
                left = deadline - time.time()
                if left <= 1:
                    break
                given = min(left, budget)
                lus1, about = checks.step_check(names, only=(c, p))
                decided, killed = _free_run_all(lus1, given, self.solvers)
                refuted.update({about[q]: f"inductive step ({p.name})"
                                for q, st in decided.items() if st == "invalid"})
                if killed:
                    break
                if given >= STUCK_AFTER:
                    refuted.update({n: "undecided" for q, n in about.items()
                                    if q not in decided and n not in refuted
                                    and (n in self.generated
                                         or given >= DECLARED_STUCK_AFTER)})
            if killed and not refuted:
                return
            if refuted:
                self.dropped.update(refuted)
                self.candidates = [n for n in names if n not in refuted]
                if deadline - time.time() <= 1:
                    return
                continue
            initiated = all(n in self._initial for n in names if n.endswith(UNGUARDED))
            if len(self._done) == len(self._programs) and initiated:
                self.proved = self.checks.axioms + names
                self.users = self._proved_users(self._programs)
            return


def houdini_progress(context: dict) -> Dict[tuple, tuple]:
    """The progress of the Houdinis of `context`, by key (`_Invariants.progress`), also of
    those only stored (`resume_houdini`): for a check in another process (tests/run_all.py,
    the workers of `parallel.py`)."""
    out = {k[1]: v for k, v in context.items() if isinstance(k, tuple) and k[:1] == (STORED,)}
    out.update({k: v.progress() for k, v in context.items() if isinstance(v, _Invariants)})
    return out


def _rank(progress: tuple) -> tuple:
    """How far a Houdini went (`_Invariants.progress`): finished, then the candidates dropped
    (Houdini only drops candidates), then the procedures done for the current ones."""
    return progress[2] is not None, len(progress[1] or ()), len(progress[5] or ())


def resume_houdini(context: dict, progress: Dict[tuple, tuple]):
    """The Houdinis of `context` go on from the `progress` of other processes
    (`houdini_progress`), where it went further: an entry of `context` with the same candidates
    takes it over; for a key without an entry, it is stored, and `_entry` builds the entry from
    it. Without a separate invariant phase, the entries are made in the workers of the checks,
    and the next properties of the file go on from them."""
    for k, p in progress.items():
        invs = context.get(k)
        if isinstance(invs, _Invariants):
            if invs.same_candidates(p) and _rank(p) > _rank(invs.progress()):
                invs.resume(p)
        else:
            old = context.get((STORED, k))
            if old is None or _rank(p) > _rank(old):
                context[(STORED, k)] = p


def invariant_summary(invs: "_Invariants", c: Palette = PLAIN) -> str:
    """One line: how many candidates (declared, generated) were proved, and dropped; in
    parameterized mode, also the cutoff and the number of users of the checks."""
    users = ""
    if invs.cutoff is not None:
        users = f"; {invs.cutoff.describe()}"
        if invs.parameterized and invs.proved is not None:
            users += f"; invariants for every n >= {_n(invs.users)}"
    if invs.proved is None:
        return (f"invariants: {c.yellow('not proved within the time')}"
                f" ({len(invs.candidates)} candidates"
                f" left, {len(invs.dropped)} dropped){users}")
    proved = [n for n in invs.proved if n not in invs.checks.axioms]
    gen = sum(1 for n in proved if n in invs.generated)
    return (f"invariants: {c.green(f'{len(proved)} proved')} ({len(proved) - gen} declared, {gen}"
            f" generated), {len(invs.dropped)} dropped{users}")


def invariant_label(invs: "_Invariants") -> str:
    """The numbers of users of a Houdini: "parameterized" (from its cutoff on), or n users."""
    return "parameterized" if invs.parameterized else f"with {_n(invs.checks.enc.system.n_users)}"


def invariant_report(context: dict) -> List[str]:
    """The invariants proved for the programs of a run (generated or declared), and the
    number of candidates dropped; with several numbers of users, each line is labelled."""
    entries = [invs for invs in context.values() if isinstance(invs, _Invariants)]
    lines = []
    for invs in entries:
        head = f"({invariant_label(invs)}) " if len(entries) > 1 else ""
        if invs.proved is None:
            lines.append(f"{head}invariants: not proved within the time")
            continue
        for n in invs.proved:
            if n not in invs.checks.axioms:
                kind = "generated" if n in invs.generated else "declared"
                lines.append(f"{head}{kind} invariant {n}: "
                             f"{pretty.expr(invs.checks.program.prop(n).formula)}")
        lines.append(f"{head}candidates dropped by Houdini: {len(invs.dropped)}")
    # the Houdinis of the workers of the checks, kept as their progress (`resume_houdini`)
    for k, p in context.items():
        if not (isinstance(k, tuple) and k[:1] == (STORED,)):
            continue
        key = k[1]
        head = f"({'parameterized' if key[6] else 'with ' + _n(key[1])}) "
        candidates, dropped, proved, generated = p[0], p[1], p[2], set(p[6])
        if proved is None:
            lines.append(f"{head}Houdini: not finished, {len(candidates)} candidates left,"
                         f" {len(dropped)} dropped")
        else:
            gen = sum(1 for n in candidates if n in generated)
            declared = len(candidates) - gen
            lines.append(f"{head}Houdini: {len(candidates)} invariants proved ({declared}"
                         f" declared, {gen} generated), {len(dropped)} dropped")
    return lines


def select_properties(program: S.Program, name: str) -> List[S.Property]:
    if name == "ALL":
        return tasks(program)
    prop = program.prop(name)
    if prop is None:
        raise KindHMLError(f"no property named '{name}' (properties: "
                           f"{', '.join(r.name for r in program.properties)})")
    return [prop]


def stem(path: str) -> str:
    return os.path.splitext(os.path.basename(path))[0]
