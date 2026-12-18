"""KindHML: verification of CHML properties of contracts with Kind 2.

Usage:
    python3 src/kindHML.py <contract.sol> <Property|ALL> [n_participants|any] <timeout> [--only_lus]

Without n_participants, the verdicts are for every number of users (the same as any).

For each property, the Lustre encoding is saved in
out_lus/<contract>_<Property>_<n>_<timeout>.lus and the verdict in
out_results/<contract>_<Property>_<n>_<timeout>.out.
"""

import argparse
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from kindhml import certificate                      # noqa: E402
from kindhml import cpu                              # noqa: E402
from kindhml import fix_hash_seed                    # noqa: E402
from kindhml import kind2                            # noqa: E402
from kindhml import smt_trace                        # noqa: E402
from kindhml import solvers                          # noqa: E402
from kindhml import verify as V                     # noqa: E402
from kindhml.colors import palette                  # noqa: E402
from kindhml.encode_formula import METHOD_COPIES, MODES, parse_expand   # noqa: E402
from kindhml.errors import KindHMLError             # noqa: E402
from kindhml.kind2 import SOLVERS                    # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify CHML properties of a contract with Kind 2.")
    ap.add_argument("contract", help="path of the contract file")
    ap.add_argument("property", help="property name, or ALL")
    ap.add_argument("n_of_participants", type=V.parse_users, nargs="?", default=None,
                    help=f"number of user addresses, or {V.ANY} (every number of users; the"
                         " default)")
    ap.add_argument("timeout", type=float,
                    help="time limit per property, in seconds (0: no limit, the search goes on"
                         " until there is a verdict)")
    ap.add_argument("--strategy", choices=V.STRATEGIES, default="portfolio",
                    help="portfolio (default): invariants, checks on free states, and Kind 2"
                         " on the transition system, in rounds of doubling budgets; kind2:"
                         " Kind 2 on the transition system only")
    ap.add_argument("--no_invgen", action="store_true",
                    help="do not generate candidate invariants (only those of the file)")
    ap.add_argument("--no_user_invariants", action="store_true",
                    help="ignore the invariants declared in the files (as candidates for"
                         " the proofs; they are still verified)")
    ap.add_argument("--no_lemmas", action="store_true",
                    help="do not load the lemmas file of the benchmark family")
    ap.add_argument("--print_invariants", action="store_true",
                    help="print the invariants proved (declared and generated)")
    ap.add_argument("--invariant_phase", type=float, default=0, metavar="SECONDS",
                    help="prove the invariants (Houdini) in a phase before the properties, with"
                         " this time limit (default 0: no phase, Houdini is one of the tasks of"
                         " the checks of the properties)")
    ap.add_argument("--from_scratch", action="store_true",
                    help="check each property from scratch, without the invariants or other"
                         " results of the properties before it (default: they are shared)")
    ap.add_argument("--kind2_invariants", choices=V.KIND2_INVARIANTS, default="none",
                    help="the invariants proved by Houdini in the program of Kind 2 on the"
                         " transition system, once Houdini has ended: none (default), as"
                         " assertions, or as one property, their conjunction")
    ap.add_argument("--users_mode", choices=V.USERS_MODES, default=None,
                    help="combined (default): the checks with the cutoff of the checks on free"
                         " values, if it is at most n_participants (proofs then hold for every"
                         " number of users from the cutoff on), and with n_participants users,"
                         " in turn; exact: n_participants users only; parameterized: the"
                         " cutoff only (DESIGN.md, Sect. 7)")
    ap.add_argument("--parameterized", dest="users_mode", action="store_const",
                    const="parameterized", help="the same as --users_mode parameterized")
    ap.add_argument("--only_lus", action="store_true", help="only generate the Lustre files")
    ap.add_argument("--certificate", default=None, metavar="DIR",
                    help="write the certificate of each verdict into"
                         " DIR/<contract>/<property>/ (CERTIFICATES.md); its counterexamples"
                         " are checked by python -m kindhml.certcheck DIR")
    ap.add_argument("--solvers", default=None, metavar="S1,S2,...",
                    help="the SMT solvers of the checks: z3, cvc5, n2l2, yicesqs, and the ones"
                         " defined with --solver_command (default: the known ones installed);"
                         " the tool decides which checks each one gets (src/kindhml/solvers.py)")
    ap.add_argument("--solver_command", action="append", default=[], metavar="NAME=COMMAND",
                    help="defines a solver: COMMAND runs it on an SMT-LIB file, with {file} and"
                         " optionally {seconds} or {ms} for its time limit, e.g."
                         " 'bitwuzla=bitwuzla --time-limit={ms} {file}'; it prints sat, unsat"
                         " or unknown, and the model for (get-model); the solver joins"
                         " --solvers (repeatable)")
    ap.add_argument("--solver", default="auto",
                    help="the solver of Kind 2's search on the transition system, one of"
                         f" {', '.join(SOLVERS)} or a defined one (default auto: from"
                         " --solvers)")
    ap.add_argument("--mode", choices=MODES, default=V.DEFAULT_MODE,
                    help=f"encoding of modalities (default: {V.DEFAULT_MODE})")
    ap.add_argument("--expand", default=",".join(V.DEFAULT_EXPAND),
                    help="finite types whose quantifiers are expanded, comma-separated "
                         f"(address, method; 'none' for none; default: "
                         f"{','.join(V.DEFAULT_EXPAND)}); method:N expands the method "
                         "quantifiers while their nested copies are at most N (default "
                         f"{METHOD_COPIES})")
    ap.add_argument("--color", choices=("auto", "always", "never"), default="auto",
                    help="colors in the messages (default: auto, on a terminal unless"
                         " $NO_COLOR is set)")
    ap.add_argument("--out_lus", default="out_lus", help="directory for the Lustre files")
    ap.add_argument("--out_results", default="out_results", help="directory for the verdicts")
    ap.add_argument("--smt_trace", default="", metavar="DIR",
                    help="save the SMT-LIB instances of the solver calls into DIR (incremental "
                         "Kind 2 traces and standalone scripts, one per check-sat), written "
                         "after each property (src/kindhml/smt_trace.py)")
    ap.add_argument("--smt_trace_logics", default="", metavar="L1,L2,...",
                    help="with --smt_trace, keep only the instances in these logics, e.g. "
                         "QF_NIA,NIA (default: all)")
    ap.add_argument("--cores", default="auto",
                    help="the cores of the check: N, or auto (every available CPU but one, the "
                         "default), or 0 (unpinned, as before the option); the process is "
                         "pinned to the first N CPUs of its affinity set")
    args = ap.parse_args()
    if args.smt_trace_logics and not args.smt_trace:
        ap.error("--smt_trace_logics needs --smt_trace")
    try:
        args.cores = cpu.resolve(args.cores)
    except ValueError:
        ap.error(f"--cores: N >= 0, or auto, not {args.cores}")
    try:                                # before any fork: the workers inherit it
        solvers.configure(solvers.parse_list(args.solvers) if args.solvers else None,
                          args.solver_command)
    except ValueError as e:
        ap.error(str(e))
    if args.solver not in ("auto",) + SOLVERS and kind2.adapter_chain(args.solver) is None:
        ap.error(f"--solver: auto, one of {', '.join(SOLVERS)}, adapter:CHAIN or a defined"
                 f" solver, not {args.solver}")
    args.users_mode = V.users_mode_of(args.users_mode)
    if args.n_of_participants is None:
        if args.strategy == "kind2" or args.users_mode == "parameterized":
            ap.error("--strategy kind2 and --users_mode parameterized need n_participants")
        args.n_of_participants = V.ANY
    if args.n_of_participants == V.ANY and (args.strategy == "kind2"
                                            or args.users_mode == "parameterized"):
        ap.error(f"{V.ANY} needs --strategy portfolio and --users_mode combined or exact")
    c, ce = palette(args.color), palette(args.color, sys.stderr)

    try:
        program, warnings = V.load(args.contract, lemmas=not args.no_lemmas)
        properties = V.select_properties(program, args.property)
    except KindHMLError as e:
        print(f"{args.contract}: {ce.red('error:')} {e}", file=sys.stderr)
        return 2
    for w in warnings:
        print(f"{args.contract}: {ce.yellow('warning:')} {w}", file=sys.stderr)

    expand = () if args.expand == "none" else tuple(x for x in args.expand.split(",") if x)
    try:
        parse_expand(expand)
    except ValueError as e:
        print(f"{args.contract}: {ce.red('error:')} --expand: {e}", file=sys.stderr)
        return 2
    name = V.stem(args.contract)
    timeout = int(args.timeout) if args.timeout == int(args.timeout) else args.timeout
    cpu.pin(args.cores)
    kind2.set_root()                    # the slice of this process's solver runs
    os.makedirs(args.out_lus, exist_ok=True)
    smt_trace.configure(args.smt_trace or None, args.smt_trace_logics or None)

    def phase(context: dict) -> None:
        """The invariant phase (--invariant_phase), if any."""
        if args.invariant_phase <= 0 or args.strategy != "portfolio" or args.only_lus:
            return
        smt_trace.start_task(args.contract, "invariants")
        start = time.time()
        entries = V.prove_invariants(program, args.n_of_participants, args.invariant_phase,
                                     context, mode=args.mode, expand=expand,
                                     invgen=not args.no_invgen,
                                     user_invariants=not args.no_user_invariants,
                                     users_mode=args.users_mode)
        elapsed = c.dim(f"[{time.time() - start:.1f}s]")
        smt_trace.finish_task(args.contract, "invariants", args.cores or 1)
        for invs in entries:
            head = f"({V.invariant_label(invs)}) " if len(entries) > 1 else ""
            print(f"{name} - {head}{V.invariant_summary(invs, c)} {elapsed}", flush=True)

    # the properties share the invariants (Houdini) and the other results in `context`,
    # unless --from_scratch
    context: dict = {}
    if not args.from_scratch:
        phase(context)
    code = 0
    for prop in properties:
        if args.from_scratch:
            context = {}
            phase(context)
        smt_trace.start_task(args.contract, prop.name)
        tag = f"{name}_{prop.name}_{args.n_of_participants}_{timeout}"
        lus_path = os.path.join(args.out_lus, tag + ".lus")
        if args.only_lus:
            users, ghost = V.kind2_target(context, program, prop, args.n_of_participants,
                                          args.users_mode, args.mode, expand,
                                          not args.no_invgen, not args.no_user_invariants)
            with open(lus_path, "w") as f:
                f.write(V.lustre_for(program, prop, users, args.mode, expand,
                                     ghost_sums=ghost))
            print(f"{name} - {prop.name}: {lus_path}")
            continue
        start_cpu = cpu.python_seconds() + (kind2.slice_cpu(os.getpid()) or 0)
        outcome = V.verify(program, prop, args.n_of_participants, args.timeout or None,
                           mode=args.mode, expand=expand, lus_path=lus_path,
                           solver=args.solver, certify=args.certificate is not None,
                           strategy=args.strategy,
                           context=context, invgen=not args.no_invgen,
                           user_invariants=not args.no_user_invariants,
                           users_mode=args.users_mode, cores=args.cores,
                           kind2_invariants=args.kind2_invariants)
        used = cpu.python_seconds() + (kind2.slice_cpu(os.getpid()) or 0) - start_cpu
        smt_trace.finish_task(args.contract, prop.name, args.cores or 1)
        print(f"{name} - {outcome.describe(c)} "
              f"{c.dim(f'(cpu {used:.1f}s)')}", flush=True)
        if args.certificate is not None:
            began = time.time()
            where = certificate.write(
                args.certificate, args.contract, program, prop, outcome,
                request={"users": str(args.n_of_participants), "users_mode": args.users_mode,
                         "strategy": args.strategy, "timeout": timeout},
                encoding={"mode": args.mode, "expand": list(expand),
                          "lemmas": not args.no_lemmas})
            print(f"{name} - {prop.name}: certificate {where} (written in"
                  f" {time.time() - began:.1f}s)", flush=True)
        os.makedirs(args.out_results, exist_ok=True)
        with open(os.path.join(args.out_results, tag + ".out"), "w") as f:
            f.write(f"{name} - {outcome.describe()}\n")      # without colors
        if outcome.status == "error":
            code = 1
    if args.print_invariants:
        for line in V.invariant_report(context):
            print(f"{name} - {line}")
    kind2.stop_slice(os.getpid())
    return code


if __name__ == "__main__":
    fix_hash_seed()
    sys.exit(main())
