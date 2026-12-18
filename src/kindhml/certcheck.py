"""The checker of certificates (CERTIFICATES.md, Sect. 6):

    python -m kindhml.certcheck DIR [--timeout SECONDS] [--solver NAME]

checks every certificate.json under DIR (as written by --certificate DIR) and prints, for each,
"accepted" with the claim it establishes, "rejected" with the first step that fails, or "no
certificate" with the note of the tool. The exit code is 0 if the certificate of every verdict
(valid or invalid) is accepted; an outcome without a verdict needs none.

A counterexample certificate is checked by Algorithm 3.2 of CERTIFICATES.md: the source files
must be those of the run (SHA-256); the initial state is checked to be one, the transactions
are replayed by the reference interpreter, which must reach the recorded final state, with
every contract constructed; the refutation at that state is run again (the enumeration, the
split), or its obligation is built again, compared with the saved file, and given to Kind 2
or z3; an extension (Lemmas 7.5, 7.6) has its side conditions computed again (`cutoff.py`).

A proof certificate is checked by Algorithm 4.3: the obligations of its derivation are built
again from the contract (`derivation.obligation_files`, in a new process) and compared with the
saved files; the claim of each node is computed again from those of its children and the side
conditions of its rule (the premises among the invariants, the cutoffs, the instances by
`instances.py`, need(not phi) = 0 for Cor. 7.8); every obligation is given to Kind 2 or z3,
which must answer as expected; the claim of the root must answer the request.
The trusted base is that of CERTIFICATES.md, Sect. 2.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile
import time
from math import ceil
from typing import List, Optional, Tuple

from . import certificate as C
from . import enumeration
from . import kind2
from . import pretty
from . import syntax as S
from .concrete import state_paths
from .cutoff import OutOfFragment, Scanner, idle_users
from .encode_trans import BALANCE, summed_maps
from .errors import KindHMLError
from .invariants import Checks
from .model import System
from .split import Splitter


class Rejected(Exception):
    """A step of the check failed."""


def _n(m: int) -> str:
    return f"{m} user" if m == 1 else f"{m} users"


# ---------------------------------------------------------------------------- sources

def load(cert: dict) -> Tuple[S.Program, S.Property, str]:
    """The program and the property of the certificate, from its source files, which must
    be unchanged (a path is taken as recorded, or else absolute); and the path of the
    contract."""
    from . import verify as V
    paths = []
    for s in cert["sources"]:
        path = s["path"] if os.path.exists(s["path"]) else s["absolute"]
        if not os.path.exists(path):
            raise Rejected(f"the source file {s['path']} is missing")
        if C._sha256(path) != s["sha256"]:
            raise Rejected(f"the source file {s['path']} has changed since the certificate"
                           " was written")
        paths.append(path)
    try:
        program, _ = V.load(paths[0], lemmas=cert["encoding"]["lemmas"])
    except KindHMLError as e:
        raise Rejected(f"the contract does not load: {e}")
    prop = program.prop(cert["property"])
    if prop is None:
        raise Rejected(f"no property {cert['property']} in the contract")
    if pretty.expr(prop.formula) != cert["formula"]:
        raise Rejected("the formula of the property differs from the recorded one")
    return program, prop, paths[0]


# ---------------------------------------------------------------------------- counterexamples

def check_counterexample(cert: dict, d: str, program: S.Program, prop: S.Property,
                         contract: str, timeout: float,
                         solver: Optional[str]) -> Tuple[str, List[str]]:
    """Algorithm 3.2: the claim established, and warnings; Rejected if a step fails."""
    m, ghost, enc = cert["users"], cert["ghost_sums"], cert["encoding"]
    if not isinstance(m, int) or m < 1:
        raise Rejected(f"not a number of users: {m!r}")
    checks = Checks(program, m, enc["mode"], enc["expand"], ghost)
    system = checks.enc.system
    warnings = []
    # 1. the initial state and the replay
    try:
        if set(cert["initial"]["balance"]) != set(system.addresses):
            raise ValueError(f"the initial balances are not those of {system.addresses}")
        st0 = C.initial_of(cert["initial"], system)
        txs = [C.tx_of(t, system) for t in cert["transactions"]]
        recorded = C.state_of(cert["final"], system)
    except (ValueError, KeyError, TypeError) as e:
        raise Rejected(f"malformed: {e}")
    for i, tx in enumerate(txs, 1):
        named = [tx.sender, tx.contract] + [v for (k, v) in tx.args.items()
                                            if _param_type(program, tx, k) == S.ADDRESS]
        if any(a not in system.addresses for a in named):
            raise Rejected(f"transaction {i} names an address outside the system")
    states = C.replay(system, st0, txs)
    final = states[-1]
    if not C.same_state(final, recorded):
        raise Rejected("the replay does not reach the recorded final state")
    reverted = [i for i in range(1, len(states)) if states[i].revert]
    if reverted:
        warnings.append(f"transactions {reverted} revert (they leave the state unchanged)")
    if cert.get("kind2_matches") is False:
        warnings.append("the final state of Kind 2 differs from the replay (the replay is"
                        " what is checked)")
    # 2. every contract constructed
    if not all(final.constructed.values()):
        raise Rejected("a contract is not constructed in the final state")
    # 3. the refutation
    how = refute(cert, d, program, prop, contract, checks, final, timeout, solver)
    # 4. the extension
    claim = f"{prop.name} fails with {_n(m)}"
    ext = cert.get("extension")
    if ext:
        claim += extension(ext, program, prop, final, m)
    _consistent(cert, m, ext is not None)
    return f"{claim} (refutation: {how})", warnings


def _param_type(program: S.Program, tx, name: str):
    c = program.contract(tx.method[0])
    return next(x.type for x in c.proc(tx.method[1]).params if x.name == name)


def refute(cert: dict, d: str, program: S.Program, prop: S.Property, contract: str,
           checks: Checks, final, timeout: float, solver: Optional[str]) -> str:
    """Step 3: the refutation of the property at the final state, run again."""
    r = cert.get("refutation", {})
    method = r.get("method")
    system = checks.enc.system
    if method == "enumeration":
        f = enumeration.prepare(program, prop)
        if f is None:
            raise Rejected("the enumeration does not apply to the property")
        value, _ = enumeration.evaluate(f, system, final, deadline=time.time() + timeout)
        if value is not False:
            raise Rejected("the enumeration does not find the property false"
                           + (" (undecided)" if value is None else ""))
        return "enumeration"
    if method == "split":
        value = Splitter(checks).check(prop, final, timeout)
        if value is not False:
            raise Rejected("the split does not find the property false"
                           + (" (undecided)" if value is None else ""))
        return "split"
    if method in ("kind2", "z3"):
        files, _ = _same_obligations(cert, d, contract)
        if method == "kind2":
            s = solver or r.get("solver") or "z3"
            out = kind2.run(files[0][1], timeout, solver=s,
                            extra_args=["--enable", "BMC", "--enable", "IND"])
            res = next((p for p in out.properties if p.name == prop.name), None)
            if res is None or res.status != "invalid":
                raise Rejected(f"Kind 2 ({s}) does not refute obligations/{files[0][0]}:"
                               f" {res.status if res else 'no result'}")
            return f"obligation {files[0][0]}, Kind 2 with {s}"
        for name, content, _ in files:
            answer = _z3(content, timeout)
            if answer == "sat":
                return f"obligation {name}, z3"
        raise Rejected("z3 answers sat on no obligation")
    raise Rejected(f"no refutation (method {method!r})")


def _same_obligations(cert: dict, d: str, contract: str):
    """The obligations and facts of the certificate built again (in a new process), which
    must be the saved ones: the same entries, and files with the same contents."""
    try:
        files, facts = C.fresh_obligation_files(cert, contract)
    except RuntimeError as e:
        raise Rejected(str(e))
    saved = cert.get("obligations", [])
    if [{"file": f"obligations/{name}", **entry} for name, _, entry in files] != saved:
        raise Rejected("the obligations are not those of the certificate built again")
    for name, content, _ in files:
        try:
            with open(os.path.join(d, "obligations", name)) as fh:
                same = fh.read() == content
        except OSError:
            raise Rejected(f"obligations/{name} is missing")
        if not same:
            raise Rejected(f"obligations/{name} differs from the one built again")
    return files, facts


def _z3(script: str, timeout: float) -> str:
    with tempfile.TemporaryDirectory(prefix="kindhml_") as tmp:
        path = os.path.join(tmp, "query.smt2")
        with open(path, "w") as f:
            f.write(script)
        secs = max(1, ceil(timeout))
        raw, _, _, _ = kind2.run_command([kind2.find_z3(), f"-T:{secs}", path], secs + 5)
    lines = [x.strip() for x in raw.splitlines() if x.strip()]
    return lines[0] if lines else ""


def extension(ext: dict, program: S.Program, prop: S.Property, final, m: int) -> str:
    """Step 4: the side conditions of Lemma 7.5 or 7.6, computed again."""
    system = System.make(program, m)
    need = Scanner(system).idle_needed(prop.formula)
    if ext.get("lemma") == "7.5":
        if need != 0:
            raise Rejected(f"Lemma 7.5 needs need(not phi) = 0, here {need}")
        return f", and with every n >= {m} (Lemma 7.5)"
    if ext.get("lemma") != "7.6":
        raise Rejected(f"no extension lemma {ext.get('lemma')!r}")
    try:
        b = C.value_of(ext["balance"], C.amount_type(system))
        listed = list(ext["idle"])
    except (ValueError, KeyError, TypeError) as e:
        raise Rejected(f"malformed extension: {e}")
    idle = idle_users(state_paths(final, system), system).get(b, [])
    if any(u not in idle for u in listed) or len(set(listed)) != len(listed):
        raise Rejected(f"the users {listed} are not idle with balance {b} in the final state")
    if len(listed) < need:
        raise Rejected(f"{len(listed)} idle users, {need} needed (Lemma 7.6)")
    if b != 0 and BALANCE in summed_maps(S.Program(program.contracts, (prop,),
                                                   program.balance_type)):
        raise Rejected("a sum of the balances occurs: Lemma 7.6 needs the balance 0")
    return f", and with every n >= {m} (Lemma 7.6, {len(listed)} idle users, {need} needed)"


def _consistent(cert: dict, m: int, extended: bool) -> None:
    """The claim answers the request: m users asked, or fewer with an extension; any m
    when every number of users is asked (Lemma 7.10)."""
    asked = cert.get("request", {}).get("users", "")
    if str(asked).isdigit():
        n = int(asked)
        if not (m == n or extended and m <= n):
            raise Rejected(f"a counterexample with {_n(m)} does not answer the request for"
                           f" {_n(n)}")


# ---------------------------------------------------------------------------- proofs

def _need(program: S.Program, formula: S.Expr) -> Optional[int]:
    """need(not phi) (`Scanner.idle_needed`), None outside the fragment."""
    try:
        return Scanner(System.make(program, 1)).idle_needed(formula)
    except OutOfFragment:
        return None


def _claim_text(c: dict) -> str:
    from .derivation import claim_text
    return claim_text(c)


def claims(node: dict, path: str, formula: S.Property, program: S.Program,
           facts: dict) -> dict:
    """The claim of the node at `path` about `formula`, computed again from the claims of its
    children and the side conditions of its rule (Algorithm 4.3); Rejected if one fails."""
    from . import derivation as D
    from . import instances
    from .invariants import UNGUARDED
    rule = node.get("rule")
    kids = node.get("from", [])
    below = formula
    if rule == "W":
        try:
            inst = D.expr_of(node["instance"]["formula"])
        except (ValueError, TypeError, KeyError) as e:
            raise Rejected(f"node {path}: malformed instance: {e}")
        why = instances.implies(inst, formula.formula, program)
        if why is not None:
            raise Rejected(f"node {path}: the instance {node['instance'].get('text')!r} is not"
                           f" shown to imply the formula: {why}")
        below = S.Property(f"{formula.name}__instance", inst, None, formula.pos)
    got = [claims(k, f"{path}.{i}", below, program, facts) for i, k in enumerate(kids, 1)]

    def one() -> Tuple[dict, dict]:
        if len(kids) != 1:
            raise Rejected(f"node {path}: rule {rule} has one premise, not {len(kids)}")
        return kids[0], got[0]

    def houdini(k: dict, kpath: str) -> dict:
        if k.get("rule") != "H":
            raise Rejected(f"node {path}: its premise is not a rule H")
        return facts.get(kpath) or {}

    if rule == "H":
        if kids:
            raise Rejected(f"node {path}: rule H has no premises")
        f = facts.get(path)
        if f is None:
            raise Rejected(f"node {path}: no facts")
        wrong = [n for n, text in node.get("formulas", {}).items()
                 if f["formulas"].get(n) != text]
        if wrong:
            raise Rejected(f"node {path}: the formulas of {', '.join(wrong)} are not those of"
                           " the candidates made again")
        return D.claim(f["users"], node["parameterized"])
    if rule == "F":
        k, c = one()
        h = houdini(k, f"{path}.1")
        allowed = set(k["invariants"]) | set(h.get("axioms", []))
        if not set(node["premises"]) <= allowed:
            raise Rejected(f"node {path}: premises {sorted(set(node['premises']) - allowed)}"
                           " are not invariants of its rule H")
        u = node["users"]
        if k["parameterized"]:
            count = facts.get(path, {}).get("count")
            if count is None or u < max(1, count):
                raise Rejected(f"node {path}: {u} users, below the cutoff of the check")
            return {"from": max(c["from"], u)}
        if c.get("users") != u:
            raise Rejected(f"node {path}: {u} users, its invariants hold with {c}")
        return {"users": u}
    if rule == "I":
        k, c = one()
        houdini(k, f"{path}.1")
        names = set(k["invariants"])
        if not (formula.invariant and k["user_invariants"]
                and (formula.name in names or formula.name + UNGUARDED in names)):
            raise Rejected(f"node {path}: {formula.name} is not one of the invariants")
        return dict(c)
    if rule == "K":
        m = node["users"]
        if node.get("assumed") and node.get("assume_as") == "assert":
            k, c = one()
            h = houdini(k, f"{path}.1")
            allowed = set(k["invariants"]) | set(h.get("axioms", []))
            if not set(node["assumed"]) <= allowed:
                raise Rejected(f"node {path}: assumed {sorted(set(node['assumed']) - allowed)}"
                               " are not invariants of its rule H")
            if not (c.get("users") == m or c.get("from", m + 1) <= m):
                raise Rejected(f"node {path}: {m} users, the invariants hold {_claim_text(c)}")
        elif kids:
            raise Rejected(f"node {path}: rule K without asserted invariants has no premises")
        return {"users": m}
    if rule == "W":
        return dict(one()[1])
    if rule == "D":
        m = node["claim"].get("users")
        _, c = one()
        if _need(program, formula.formula) != 0:
            raise Rejected(f"node {path}: Cor. 7.8 needs need(not phi) = 0")
        if not isinstance(m, int) or not (c.get("all") or "from" in c
                                          or c.get("users", 0) >= m):
            raise Rejected(f"node {path}: no proof with at least {m} users below")
        return {"users": m}
    if rule == "C":
        m = node["claim"].get("users")
        _, c = one()
        if not isinstance(m, int) or not (c.get("all") or c.get("from", m + 1) <= m
                                          or c.get("users") == m):
            raise Rejected(f"node {path}: {_claim_text(c)} does not give {_n(m)}")
        return {"users": m}
    if rule == "A":
        if any(c.get("all") for c in got):
            return {"all": True}
        froms = [c["from"] for c in got if "from" in c]
        if not froms:
            raise Rejected(f"node {path}: no premise for every n >= L")
        low = min(froms)
        downward = _need(program, formula.formula) == 0
        for m in range(1, low):
            if not any(c.get("users") == m or downward and ("from" in c
                                                            or c.get("users", 0) >= m)
                       for c in got):
                raise Rejected(f"node {path}: {_n(m)} is not covered")
        return {"all": True}
    raise Rejected(f"node {path}: no rule {rule!r}")


def discharge(files: list, d: str, timeout: float, solver: Optional[str]) -> int:
    """Every obligation given to its solver, which must answer as expected; the number of
    obligations. A Kind 2 obligation goes to the solver recorded (`solver` first, if given),
    then to the others, as the tool does (`verify._free_run`): its properties must all be
    valid, each in some run."""
    from .verify import FREE_SOLVERS, LIGHT_ENGINES, _solvers_for
    for name, content, entry in files:
        if entry["kind"] == "smt2":
            answer = _z3(content, timeout)
            if answer != entry["expected"]:
                raise Rejected(f"obligations/{name}: z3 answers {answer or 'nothing'},"
                               f" expected {entry['expected']}")
            continue
        wanted = set(entry["properties"])
        order = [x for x in [solver, entry.get("solver")] if x] + list(FREE_SOLVERS)
        valid: set = set()
        engines = None if entry.get("transition_system") else LIGHT_ENGINES
        for s in _solvers_for(content, tuple(dict.fromkeys(order))):
            out = kind2.run(content, timeout, solver=s, extra_args=engines)
            for p in out.properties:
                if p.name in wanted and p.status == "invalid":
                    raise Rejected(f"obligations/{name}: Kind 2 ({s}) refutes {p.name}")
                if p.status == "valid":
                    valid.add(p.name)
            if valid >= wanted:
                break
        if not valid >= wanted:
            raise Rejected(f"obligations/{name}: Kind 2 does not prove"
                           f" {', '.join(sorted(wanted - valid))}")
    return len(files)


def _answers(cert: dict, c: dict, program: S.Program, prop: S.Property) -> None:
    """The claim of the root answers the request: N users, or every number of users."""
    asked = str(cert.get("request", {}).get("users", ""))
    if asked.isdigit():
        n = int(asked)
        if c.get("all") or c.get("from", n + 1) <= n or c.get("users") == n:
            return
        if c.get("users", 0) > n and _need(program, prop.formula) == 0:
            return                              # Cor. 7.8
        raise Rejected(f"the proof holds {_claim_text(c)}, not with {_n(n)}")
    if not c.get("all"):
        raise Rejected(f"the proof holds {_claim_text(c)}, not with every number of users")


def check_proof(cert: dict, d: str, program: S.Program, prop: S.Property, contract: str,
                timeout: float, solver: Optional[str]) -> Tuple[str, List[str]]:
    """Algorithm 4.3: the claim established, and warnings; Rejected if a step fails."""
    files, facts = _same_obligations(cert, d, contract)
    try:
        c = claims(cert["derivation"], "1", prop, program, facts)
    except (KeyError, TypeError) as e:
        raise Rejected(f"malformed derivation: {e!r}")
    _answers(cert, c, program, prop)
    count = discharge(files, d, timeout, solver)
    return f"{prop.name} holds {_claim_text(c)} ({count} obligations)", []


# ---------------------------------------------------------------------------- driver

def check(d: str, timeout: float, solver: Optional[str]) -> Tuple[str, str, List[str]]:
    """The certificate in the directory d: (accepted / rejected / none, text, warnings)."""
    try:
        with open(os.path.join(d, "certificate.json")) as f:
            cert = json.load(f)
    except (OSError, ValueError) as e:
        return "rejected", f"unreadable certificate.json: {e}", []
    if cert.get("format") != C.FORMAT:
        return "rejected", f"format {cert.get('format')!r}, expected {C.FORMAT}", []
    kind = cert.get("kind")
    if kind not in ("counterexample", "proof"):
        return "none", cert.get("note", f"no certificate of kind {kind!r}"), []
    expected = "invalid" if kind == "counterexample" else "valid"
    if cert.get("verdict") != expected:
        return "rejected", f"a {kind} for the verdict {cert.get('verdict')!r}", []
    try:
        program, prop, contract = load(cert)
        run = check_counterexample if kind == "counterexample" else check_proof
        claim, warnings = run(cert, d, program, prop, contract, timeout, solver)
    except Rejected as e:
        return "rejected", str(e), []
    return "accepted", claim, warnings


def _verdict(d: str) -> Optional[str]:
    try:
        with open(os.path.join(d, "certificate.json")) as f:
            return json.load(f).get("verdict")
    except (OSError, ValueError):
        return None


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(prog="python -m kindhml.certcheck",
                                 description="Check the certificates written by --certificate.")
    ap.add_argument("dir", help="the directory given to --certificate, or one certificate's")
    ap.add_argument("--timeout", type=float, default=60.0,
                    help="seconds for each solver run or enumeration (default 60)")
    ap.add_argument("--solver", default=None,
                    help="the SMT solver of Kind 2 (default: the one recorded)")
    args = ap.parse_args(argv)
    dirs = sorted(root for root, _, files in os.walk(args.dir) if "certificate.json" in files)
    if not dirs:
        print(f"{args.dir}: no certificate.json", file=sys.stderr)
        return 2
    code = 0
    for d in dirs:
        status, text, warnings = check(d, args.timeout, args.solver)
        name = os.path.relpath(d, args.dir) if d != args.dir else d
        print(f"{name}: {'no certificate' if status == 'none' else status}: {text}")
        for w in warnings:
            print(f"{name}:   warning: {w}")
        if status != "accepted" and not (status == "none" and _verdict(d) not in ("valid",
                                                                                 "invalid")):
            code = 1
    return code


if __name__ == "__main__":
    sys.exit(main())
