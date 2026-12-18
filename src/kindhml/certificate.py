"""Certificates of the verdicts (option --certificate DIR; CERTIFICATES.md).

A counterexample certificate (CERTIFICATES.md, Sect. 3) is built in the process that finds the
counterexample, as a dictionary of JSON values (`Outcome.certificate`): picklable, so that it
crosses the pipes of `parallel.py`. Its obligation, if any (a Lustre program or an SMT-LIB
script that refutes the property at the final state), is written by `write`, in the process
that writes the certificate, from its description: such programs can be large (19 million
characters at a state of lending_amm_real_v3 Liquidation_attack_any), and the checker
(`certcheck.py`) builds them again anyway.

Values in JSON: integers and booleans as such, addresses as their names, reals as strings
("3/2", "5"); the types of the contract give them back (`value_of`).
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

from . import pretty
from . import syntax as S
from .encode_trans import BLOCKS, key_field, param_var, proc_const
from .model import System
from .reference import Interpreter, State, Tx, default, initial_state

FORMAT = 1


# ---------------------------------------------------------------------------- values

def value_json(v):
    """A value of the reference interpreter as a JSON value."""
    if isinstance(v, Fraction):
        return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"
    if isinstance(v, dict):
        return {k: value_json(x) for k, x in v.items()}
    return v


def value_of(j, t: S.AnyType):
    """The value of type t of the JSON value j (`value_json`)."""
    if isinstance(t, S.MapType):
        return {k: value_of(x, t.value) for k, x in j.items()}
    if t == S.BOOL:
        if not isinstance(j, bool):
            raise ValueError(f"not a boolean: {j!r}")
        return j
    if t == S.ADDRESS:
        if not isinstance(j, str):
            raise ValueError(f"not an address: {j!r}")
        return j
    if t == S.REAL:
        if isinstance(j, bool) or not isinstance(j, (str, int)):
            raise ValueError(f"not a number: {j!r}")
        return Fraction(j)
    if isinstance(j, bool) or not isinstance(j, int):
        raise ValueError(f"not an integer: {j!r}")
    return j


def _show(v) -> str:
    return str(value_json(v))


# ---------------------------------------------------------------------------- states

def amount_type(system: System) -> S.Type:
    return system.program.balance_type


def state_json(st: State, system: System) -> dict:
    """The state, without the offsets of the sums (zero in a reachable state)."""
    fields = {}
    for c in system.contracts:
        for f in c.fields:
            fields[f"{c.name}.{f.name}"] = value_json(st.fields[(c.name, f.name)])
    return {"balance": {a: value_json(st.balance[a]) for a in system.addresses},
            "block": st.block_num, "revert": st.revert,
            "constructed": {c.name: st.constructed[c.name] for c in system.contracts},
            "fields": fields}


def state_of(d: dict, system: System) -> State:
    """The state of `state_json`. Raises ValueError, KeyError or TypeError if d is not one."""
    amount = amount_type(system)
    st = initial_state(system, {})
    st.balance = {a: value_of(d["balance"][a], amount) for a in system.addresses}
    st.block_num = value_of(d["block"], S.INT)
    st.revert = value_of(d["revert"], S.BOOL)
    st.constructed = {c.name: value_of(d["constructed"][c.name], S.BOOL)
                      for c in system.contracts}
    for c in system.contracts:
        for f in c.fields:
            st.fields[(c.name, f.name)] = value_of(d["fields"][f"{c.name}.{f.name}"], f.type)
    return st


def initial_json(st0: State, system: System) -> dict:
    """The initial state σ_0 of a counterexample: the balance of every address and the block
    number (no contract is constructed, and the fields have their default values)."""
    return {"balance": {a: value_json(st0.balance[a]) for a in system.addresses},
            "block": st0.block_num}


def initial_of(d: dict, system: System) -> State:
    """The initial state of `initial_json`; ValueError if a balance or the block number is
    negative."""
    amount = amount_type(system)
    balances = {a: value_of(d["balance"][a], amount) for a in system.addresses}
    block = value_of(d["block"], S.INT)
    if any(v < 0 for v in balances.values()) or block < 0:
        raise ValueError("a negative balance or block number in the initial state")
    return initial_state(system, balances, block)


def is_initial(st: State, system: System) -> bool:
    """Whether st is an initial state: no contract constructed, the default fields, the flag
    clear, nonnegative balances and block number."""
    return (st == initial_state(system, dict(st.balance), st.block_num)
            and all(v >= 0 for v in st.balance.values()) and st.block_num >= 0)


def initial_line(d: dict) -> str:
    """The initial state of `initial_json` in one line: the nonzero balances and the block
    number."""
    shown = [f"balance[{a}] = {v}" for a, v in d["balance"].items() if v not in (0, "0")]
    rest = "every other balance 0" if shown else "every balance 0"
    return ", ".join(shown + [rest]) + f", block number {d['block']}"


def initial_text(st0: State, system: System) -> str:
    return initial_line(initial_json(st0, system))


def state_text(st: State, system: System) -> str:
    """The contracts constructed, and the values of a state that differ from those of the
    initial state with zero balances, in one line."""
    zero = initial_state(system, {})
    built = [c for c, v in st.constructed.items() if v]
    out = [f"constructed: {', '.join(built) if built else 'none'}"]
    out += [f"balance[{a}] = {_show(v)}" for a, v in st.balance.items() if v != 0]
    for (c, f), v in st.fields.items():
        if isinstance(v, dict):
            out += [f"{c}.{f}[{a}] = {_show(x)}" for a, x in v.items()
                    if x != zero.fields[(c, f)][a]]
        elif v != zero.fields[(c, f)]:
            out.append(f"{c}.{f} = {_show(v)}")
    if st.block_num:
        out.append(f"block number {st.block_num}")
    if st.revert:
        out.append("the last transaction reverted")
    return "; ".join(out[:1] + [", ".join(out[1:]) or "every other value at its default"])


# ---------------------------------------------------------------------------- transactions

def tx_json(tx: Tx) -> dict:
    return {"sender": tx.sender, "contract": tx.contract,
            "procedure": f"{tx.method[0]}.{tx.method[1]}",
            "args": {k: value_json(v) for k, v in tx.args.items()},
            "value": value_json(tx.value), "blocks": tx.blocks}


def tx_of(d: dict, system: System) -> Tx:
    """The transaction of `tx_json`; ValueError if its procedure or arguments do not match
    the contracts."""
    cname, pname = d["procedure"].split(".", 1)
    c = system.program.contract(cname)
    p = c.proc(pname) if c is not None else None
    if p is None:
        raise ValueError(f"no procedure {d['procedure']}")
    types = {x.name: x.type for x in p.params}
    if set(d["args"]) != set(types):
        raise ValueError(f"the arguments of {d['procedure']} are {sorted(types)}")
    args = {k: value_of(v, types[k]) for k, v in d["args"].items()}
    return Tx(value_of(d["sender"], S.ADDRESS), value_of(d["contract"], S.ADDRESS),
              (cname, pname), args, value_of(d["value"], amount_type(system)),
              value_of(d["blocks"], S.INT))


def describe_tx(tx: Tx) -> str:
    args = ", ".join(f"{k}={_show(v)}" for k, v in tx.args.items())
    value = f" $ {_show(tx.value)}" if tx.value else ""
    blocks = f" @ {tx.blocks}" if tx.blocks else ""
    target = "" if tx.contract == tx.method[0] else f" (called address {tx.contract})"
    return f"{tx.sender} : {tx.method[0]}.{tx.method[1]}({args}){value}{blocks}{target}"


def same_state(a: State, b: State) -> bool:
    """The states agree on the balances, the constructed flags, the fields and the block
    number (not on the flag of a reverted last transaction)."""
    return (a.balance == b.balance and a.constructed == b.constructed and a.fields == b.fields
            and a.block_num == b.block_num)


def replay(system: System, st0: State, txs: List[Tx]) -> List[State]:
    """The states s_0 = st0, ..., s_k of the flagged transitions of the reference interpreter
    by the transactions (a reverted one leaves the state unchanged, with the flag set)."""
    interp = Interpreter(system)
    states = [st0]
    for tx in txs:
        states.append(interp.step(states[-1], tx))
    return states


# ---------------------------------------------------------------------------- Kind 2

def _streams(cex: list, main: str = "main") -> Dict[str, Dict[int, object]]:
    out: Dict[str, Dict[int, object]] = {}
    for block in cex or []:
        if block.get("name") != main:
            continue
        for stream in block.get("streams", []):
            out[stream["name"]] = {int(k): v for k, v in stream.get("instantValues", [])}
    return out


def _kind2_value(v, t: S.AnyType):
    """A value of a Kind 2 counterexample (JSON) as a value of type t."""
    if isinstance(v, dict) and set(v) == {"num", "den"}:
        v = Fraction(v["num"], v["den"])
    if t == S.ADDRESS:
        if not (isinstance(v, str) and v.startswith("A_")):
            raise ValueError(f"not an address constant: {v!r}")
        return v[2:]
    if t == S.REAL:
        return Fraction(v)
    if t in (S.INT, S.UINT):
        if isinstance(v, Fraction):
            if v.denominator != 1:
                raise ValueError(f"not an integer: {v}")
            return v.numerator
        return int(v)
    return v


def kind2_trace(cex: list, system: System) -> Tuple[State, List[Tx]]:
    """The initial state and the transactions of a Kind 2 counterexample of a transition
    system of the encoder (the program of `verify.lustre_for`, or `Checks.reach_check`):
    σ_0 from the balances and the block number of the state s at step 0, and from each step
    but the last the transaction t (its procedure from t.fx, its arguments from the parameters
    of that procedure). ValueError if the streams are not of such a system."""
    streams = _streams(cex)
    steps = max((len(v) for v in streams.values()), default=0)
    if steps == 0:
        raise ValueError("an empty counterexample")
    amount = amount_type(system)

    def at(name: str, step: int, t: S.AnyType, missing=None):
        values = streams.get(name)
        if values is None or step not in values:
            if missing is not None:
                return missing
            raise ValueError(f"no value of {name} at step {step}")
        return _kind2_value(values[step], t)

    balances = {a: at(f"s.balance.{key_field(a)}", 0, amount) for a in system.addresses}
    block = at("s.block_num", 0, S.INT, missing=0) if system.uses_block_num else 0
    st0 = initial_state(system, balances, block)
    procs = {proc_const(c.name, p.name): (c, p) for c, p in system.methods}
    txs = []
    for i in range(steps - 1):
        fx = streams.get("t.fx", {}).get(i)
        if fx not in procs:
            raise ValueError(f"no procedure {fx!r} at step {i}")
        c, p = procs[fx]
        args = {x.name: at(f"t.{param_var(c.name, p.name, x.name)}", i, x.type)
                for x in p.params}
        txs.append(Tx(at("t.sender", i, S.ADDRESS), at("t.cx", i, S.ADDRESS), (c.name, p.name),
                      args, at("t.value", i, amount),
                      at(f"t.{BLOCKS}", i, S.INT, missing=0) if system.uses_block_num else 0))
    return st0, txs


def kind2_final(cex: list, system: System) -> State:
    """The state s at the last step of a Kind 2 counterexample of a transition system."""
    streams = _streams(cex)
    steps = max((len(v) for v in streams.values()), default=0)
    st = initial_state(system, {})

    def at(name: str, t: S.AnyType, fallback):
        values = streams.get(name)
        return _kind2_value(values[steps - 1], t) if values and steps - 1 in values \
            else fallback

    amount = amount_type(system)
    zero = Fraction(0) if amount == S.REAL else 0
    st.balance = {a: at(f"s.balance.{key_field(a)}", amount, zero) for a in system.addresses}
    st.revert = at("s.revert", S.BOOL, False)
    st.block_num = at("s.block_num", S.INT, 0)
    st.constructed = {c.name: at(f"s.constructed_{c.name}", S.BOOL, False)
                      for c in system.contracts}
    for c in system.contracts:
        for f in c.fields:
            name = f"s.{c.name}_{f.name}"
            if isinstance(f.type, S.MapType):
                st.fields[(c.name, f.name)] = {
                    a: at(f"{name}.{key_field(a)}", f.type.value, default(f.type.value, system))
                    for a in system.addresses}
            else:
                st.fields[(c.name, f.name)] = at(name, f.type, default(f.type, system))
    return st


# ---------------------------------------------------------------------------- certificates

def counterexample(system: System, st0: State, txs: List[Tx], source: str) -> dict:
    """The trace part of a counterexample certificate (CERTIFICATES.md, Def. 3.1, items 1-4),
    with the final state computed by the reference interpreter."""
    final = replay(system, st0, list(txs))[-1]
    return {"kind": "counterexample", "source": source, "users": system.n_users,
            "ghost_sums": system.ghost_sums, "initial": initial_json(st0, system),
            "transactions": [tx_json(tx) for tx in txs], "final": state_json(final, system)}


def zero_balances(cert: dict, users: List[str], system: System) -> None:
    """Sets to 0 the initial balances of `users` (who take no part in the trace, Sect. 7.4 of
    DESIGN.md), and computes the final state again."""
    amount = amount_type(system)
    zero = value_json(Fraction(0) if amount == S.REAL else 0)
    for u in users:
        cert["initial"]["balance"][u] = zero
    st0 = initial_of(cert["initial"], system)
    txs = [tx_of(t, system) for t in cert["transactions"]]
    cert["final"] = state_json(replay(system, st0, txs)[-1], system)


def universals_text(values: Optional[Dict[str, object]]) -> str:
    """The values of the universal variables, by the names of the inputs of the checks (q_x_3
    for a variable x): shown as x, unless two inputs have the same variable."""
    if not values:
        return ""
    base = {n: (n[2:].rsplit("_", 1)[0] if n.startswith("q_") else n) for n in values}
    clash = len(set(base.values())) < len(base)
    return ", ".join(f"{n if clash else base[n]} = {_show(v)}"
                     for n, v in sorted(values.items()))


REFUTATIONS = {
    "enumeration": "the enumeration of the arguments of the calls (DESIGN.md, Sect. 7.10)",
    "split": "the split of the finite quantifiers (DESIGN.md, Sect. 7.14)",
    "kind2": "Kind 2 on the property at the final state",
    "z3": "z3 on the property at the final state",
    "none": "none found",
}


def summary(cert: dict, line: str) -> str:
    """The certificate for a reader (summary.txt)."""
    out = [line.split("\n")[0], ""]
    if cert.get("kind") == "proof":
        from . import derivation
        out.append("proof: the derivation below, each node with its rule, its claim and its"
                   " obligations")
        out += derivation.summary_lines(cert["derivation"], cert.get("obligations", []))
        return "\n".join(out) + "\n"
    if cert.get("kind") != "counterexample":
        out.append(cert.get("note", "no certificate"))
        return "\n".join(out) + "\n"
    system = cert["_system"]
    st0 = initial_of(cert["initial"], system)
    out.append(f"counterexample with {cert['users']} user{'s' if cert['users'] > 1 else ''}"
               f" (found by {cert['source']})")
    out.append(f"initial state: {initial_text(st0, system)}")
    out.append("transactions:")
    for i, t in enumerate(cert["transactions"], 1):
        out.append(f"  {i}. {describe_tx(tx_of(t, system))}")
    out.append(f"final state: {state_text(state_of(cert['final'], system), system)}")
    r = cert.get("refutation", {})
    if r.get("universals"):
        out.append(f"universal values: {universals_text(r['universals'])}")
    how = REFUTATIONS.get(r.get("method", "none"), r.get("method"))
    out.append(f"refutation: {how}" + (f" ({r['solver']})" if r.get("solver") else "")
               + "".join(f"; obligation {o['file']} (expected: {o['expected']})"
                         for o in cert.get("obligations", [])))
    ext = cert.get("extension")
    if ext:
        if ext["lemma"] == "7.5":
            out.append("extension: Lemma 7.5 (no address variable is universal in the negation"
                       " of the property): the property fails for every larger number of"
                       " users")
        else:
            zeroed = (f"; the initial balances of {', '.join(ext['zeroed'])}, who take no"
                      " part in the trace, set to 0" if ext.get("zeroed") else "")
            out.append(f"extension: Lemma 7.6, users {', '.join(ext['idle'])} idle for the"
                       f" balance {ext['balance']} ({ext['need']} needed){zeroed}: the property"
                       " fails for every larger number of users")
    return "\n".join(out) + "\n"


def _sha256(path: str) -> str:
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _commit() -> str:
    here = os.path.dirname(os.path.abspath(__file__))
    try:
        out = subprocess.run(["git", "-C", here, "rev-parse", "HEAD"], capture_output=True,
                             text=True, timeout=10)
        dirty = subprocess.run(["git", "-C", here, "status", "--porcelain", "--", ".."],
                               capture_output=True, text=True, timeout=10).stdout.strip()
        if out.returncode != 0:
            return "unknown (not a git checkout)"
        return out.stdout.strip() + (" (with uncommitted changes)" if dirty else "")
    except (OSError, subprocess.SubprocessError):
        return "unknown (not a git checkout)"


def sources(contract: str, lemmas: bool) -> List[dict]:
    """The files that the program and its properties come from (`verify.load`): the contract,
    and in a family spec.hml, <stem>.hml and, with the lemmas, lemmas.hml; each with its path
    and SHA-256."""
    from .verify import LEMMAS_FILE, SPEC
    folder = os.path.dirname(contract)
    stem = os.path.splitext(os.path.basename(contract))[0]
    paths = [contract]
    if os.path.exists(os.path.join(folder, SPEC)):
        paths += [p for p in [os.path.join(folder, SPEC), os.path.join(folder, stem + ".hml")]
                  + ([os.path.join(folder, LEMMAS_FILE)] if lemmas else [])
                  if os.path.exists(p)]
    return [{"path": p, "absolute": os.path.abspath(p), "sha256": _sha256(p)} for p in paths]


def directory_of(root: str, contract: str, prop: str) -> str:
    return os.path.join(root, os.path.splitext(os.path.basename(contract))[0], prop)


def obligation_files(cert: dict, program: S.Program, prop: S.Property,
                     encoding: dict) -> List[Tuple[str, str, dict]]:
    """The obligations of a counterexample certificate: (file name, content, entry); the
    program of the check at the final state for a refutation by Kind 2, the SMT-LIB query
    of `direct.py` (one per case) for one by z3."""
    method = cert.get("refutation", {}).get("method")
    if method not in ("kind2", "z3"):
        return []
    from .concrete import state_literal
    from .invariants import Checks
    checks = Checks(program, cert["users"], encoding["mode"], encoding["expand"],
                    cert["ghost_sums"])
    system = checks.enc.system
    literal = state_literal(state_of(cert["final"], system), system, checks.enc)
    claim = f"{prop.name} is false at the final state"
    if method == "kind2":
        return [("1.lus", checks.concrete_check(prop, literal),
                 {"kind": "lus", "expected": "invalid", "property": prop.name,
                  "claim": claim})]
    [query] = checks.direct_queries([checks.concrete_goal(prop, literal)], free_state=False)
    cases = query.cases if hasattr(query, "cases") else [({}, query)]
    return [(f"{i}.smt2", q.smtlib(),
             {"kind": "smt2", "expected": "sat" if len(cases) == 1 else "sat in one case",
              "claim": claim + (f" (case {fixed})" if fixed else "")})
            for i, (fixed, q) in enumerate(cases, 1)]


def fresh_obligation_files(cert: dict, contract: str
                           ) -> Tuple[List[Tuple[str, str, dict]], Dict[str, dict]]:
    """The obligations of a certificate (`obligation_files` for a counterexample,
    `derivation.obligation_files` for a proof) and the facts of the nodes of a proof (empty
    for a counterexample), computed in a new Python process with PYTHONHASHSEED=0 from the
    contract file and the certificate: z3 orders the arguments of a simplified term by the
    order in which terms were made in the process, so the SMT-LIB script of a query depends on
    what the process did before (2026-12-18: three of 13 scripts differed when built again).
    The tool and the checker both build the obligations so."""
    package = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    env = dict(os.environ, PYTHONHASHSEED="0",
               PYTHONPATH=os.pathsep.join([package] + [x for x in [os.environ.get(
                   "PYTHONPATH")] if x]))
    out = subprocess.run([sys.executable, "-m", "kindhml.certificate"],
                         input=json.dumps({"cert": cert, "contract": contract}),
                         capture_output=True, text=True, env=env)
    if out.returncode != 0:
        raise RuntimeError(f"the obligations could not be built: {out.stderr.strip()[-2000:]}")
    data = json.loads(out.stdout)
    return [tuple(x) for x in data["files"]], data["facts"]


def _obligations_main() -> None:
    """The child process of `fresh_obligation_files`."""
    from .verify import load
    data = json.load(sys.stdin)
    cert = data["cert"]
    program, _ = load(data["contract"], lemmas=cert["encoding"]["lemmas"])
    prop = program.prop(cert["property"])
    if cert.get("kind") == "proof":
        from . import derivation
        files, facts = derivation.obligation_files(cert, program, prop)
    else:
        files, facts = obligation_files(cert, program, prop, cert["encoding"]), {}
    json.dump({"files": files, "facts": facts}, sys.stdout)


def write(root: str, contract: str, program: S.Program, prop: S.Property, outcome,
          request: dict, encoding: dict) -> str:
    """Writes the certificate of `outcome` into root/<contract>/<property>/ (CERTIFICATES.md,
    Sect. 5): certificate.json, summary.txt and the obligations. Returns the directory."""
    d = directory_of(root, contract, prop.name)
    if os.path.isdir(os.path.join(d, "obligations")):
        shutil.rmtree(os.path.join(d, "obligations"))
    os.makedirs(d, exist_ok=True)
    cert = dict(outcome.certificate) if outcome.certificate else {
        "kind": "none", "note": ("the outcome is not a verdict"
                                 if outcome.status not in ("valid", "invalid")
                                 else "no certificate for this verdict (not implemented)")}
    head = {"format": FORMAT, "tool": {"commit": _commit()},
            "contract": contract, "sources": sources(contract, encoding.get("lemmas", True)),
            "property": prop.name, "formula": pretty.expr(prop.formula),
            "verdict": outcome.status, "line": outcome.describe(),
            "request": request, "encoding": encoding}
    cert = {**head, **cert}
    if cert.get("kind") in ("counterexample", "proof"):
        entries = []
        try:
            files, facts = fresh_obligation_files(cert, contract)
        except RuntimeError as e:
            # a defect of the tool: the certificate says so, with what it would have been
            failed = {k: v for k, v in cert.items() if k not in head}
            cert = {**head, "kind": "none", "note": str(e), "failed": failed}
            files, facts = [], {}
        if files:
            os.makedirs(os.path.join(d, "obligations"))
        for name, content, entry in files:
            with open(os.path.join(d, "obligations", name), "w") as f:
                f.write(content)
            entries.append({"file": f"obligations/{name}", **entry})
        if cert.get("kind") != "none":
            cert["obligations"] = entries
        if facts:
            cert["facts"] = facts
    with open(os.path.join(d, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=1)
        f.write("\n")
    shown = dict(cert)
    if cert.get("kind") == "counterexample":
        shown["_system"] = System.make(program, cert["users"], cert["ghost_sums"])
    with open(os.path.join(d, "summary.txt"), "w") as f:
        f.write(summary(shown, outcome.describe()))
    return d


if __name__ == "__main__":
    _obligations_main()
