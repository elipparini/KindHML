"""Proof certificates (CERTIFICATES.md, Sect. 4): the derivations that `verify.py` records with
--certificate, and the obligations of their nodes.

A derivation is a tree of nodes, JSON dictionaries {"rule", "claim", ..., "from": [nodes]}. A
claim is {"users": n} (the formula holds with n users), {"from": L} (with every n >= L) or
{"all": true}; it is about the property, or, below a rule W, about its instance. The rules:

  H  Houdini: the invariants `invariants` (by name; the generated ones are rebuilt from their
     names, `invgen.named`) and the built-in facts hold with `users` users, or from them on
     (`parameterized`). Obligations: the step of each procedure (`Checks.step_conj_checks`),
     the initiation of the unguarded invariants (`Checks.initiation_check`), the step of each
     procedure for the built-in facts written as formulas (`builtin_properties`), and their
     implication of the facts that the encoding assumes (`builtin_check`).
  F  a check on a free state of `users` users with the invariants `premises` of its rule H
     (`Checks.property_check`, or the queries of `direct.py` when `check` is "z3").
  I  the property is one of the invariants of its rule H.
  K  Kind 2 on the transition system with `users` users (`verify.lustre_for`), with the
     invariants `assumed` asserted (then its rule H gives them) or as a property.
  W  `instance`, a formula that implies the formula of the node (checked by `instances.py`).
  D  fewer users (Cor. 7.8), C  a proof from L on, for n >= L (Prop. 7.9),
  A  every number of users (Lemma 7.11).

The obligations are made by `obligation_files`, in a new process (`certificate.py`), from the
contract and the derivation; the checker (`certcheck.py`) makes them again and compares.
"""

from __future__ import annotations

from dataclasses import fields, is_dataclass, replace
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

from . import lustre as L
from . import pretty
from . import syntax as S

BUILTIN = "_builtin"


# ---------------------------------------------------------------------------- formulas as JSON

def expr_json(e):
    """A resolved formula (or any node of `syntax.py`) as a JSON value."""
    if is_dataclass(e) and not isinstance(e, type):
        out = {"_": type(e).__name__}
        for f in fields(e):
            out[f.name] = expr_json(getattr(e, f.name))
        return out
    if isinstance(e, tuple):
        return {"_tuple": [expr_json(x) for x in e]}
    if isinstance(e, Fraction):
        return {"_fraction": str(e)}
    return e


_NODES = (S.Expr, S.Type, S.MapType, S.Pos)


def expr_of(j):
    """The formula of `expr_json`. ValueError if j is not one."""
    if isinstance(j, dict):
        if "_tuple" in j:
            return tuple(expr_of(x) for x in j["_tuple"])
        if "_fraction" in j:
            return Fraction(j["_fraction"])
        cls = getattr(S, str(j.get("_")), None)
        if not (isinstance(cls, type) and issubclass(cls, _NODES) and is_dataclass(cls)):
            raise ValueError(f"not a node of a formula: {j.get('_')!r}")
        return cls(**{k: expr_of(v) for k, v in j.items() if k != "_"})
    if isinstance(j, list):
        raise ValueError("a list in a formula")
    return j


# ---------------------------------------------------------------------------- nodes

def claim(users: int, parameterized: bool) -> dict:
    return {"from": users} if parameterized else {"users": users}


def claim_text(c: dict) -> str:
    if c.get("all"):
        return "with every number of users"
    if "from" in c:
        return f"with every n >= {c['from']} users"
    return f"with {c['users']} user" + ("" if c["users"] == 1 else "s")


def houdini(invs, user_invariants: bool, names: Optional[List[str]] = None,
            users: Optional[int] = None) -> dict:
    """Rule H for the invariants of the Houdini `invs` (`verify._Invariants`): `names`
    (default: those it proved), holding with `users` users (default: those of its proof), or
    from them on in parameterized mode. The candidates it was made with (the declared
    invariants, if `user_invariants`, and the generated ones) fix the program of its checks."""
    axioms = invs.checks.axioms
    names = [n for n in (invs.proved if names is None else names) if n not in axioms]
    users = invs.users if users is None else users
    return {"rule": "H", "parameterized": invs.parameterized,
            "base_users": invs.checks.enc.system.n_users, "user_invariants": user_invariants,
            "generated": sorted(invs.generated), "invariants": names,
            "formulas": formulas(invs.checks.program, names),
            "claim": claim(users, invs.parameterized)}


def formulas(program: S.Program, names: List[str]) -> Dict[str, str]:
    """The invariants `names` of a program of Houdini, printed (for the reader; the checker
    compares them with those of the candidates made again)."""
    return {n: pretty.expr(r.formula) for n in names if (r := program.prop(n)) is not None}


def free(h: dict, users: int, premises: List[str], split: bool, witnesses: bool,
         direct: bool, solver: str) -> dict:
    """Rule F above the rule H `h`: a check on a free state (`Checks.property_check` with
    `split` and the witness premises if `witnesses`; with `direct`, the queries of
    `direct.py`, split into cases)."""
    c = ({"from": max(h["claim"]["from"], users)} if h["parameterized"]
         else {"users": users})
    return {"rule": "F", "users": users, "premises": list(premises), "split": split,
            "witnesses": witnesses, "check": "z3" if direct else "kind2", "solver": solver,
            "claim": c, "from": [h]}


def inductive(h: dict) -> dict:
    """Rule I: the property is one of the invariants of the rule H `h`."""
    return {"rule": "I", "claim": dict(h["claim"]), "from": [h]}


def kind2(users: int, engine: str, solver: str, ghost: bool, lemmas: bool,
          assumed: Optional[List[str]] = None, assume_as: str = "assert",
          user_invariants: bool = True, h: Optional[dict] = None) -> dict:
    """Rule K: Kind 2 proved the property in the program of `verify.lustre_for` with `users`
    users, with the invariants `assumed` (`verify.proved_formulas`) asserted (proved by the
    rule H `h`) or as a property."""
    return {"rule": "K", "users": users, "engine": engine, "solver": solver,
            "ghost_sums": ghost, "lemmas": lemmas, "assumed": list(assumed or []),
            "assume_as": assume_as, "user_invariants": user_invariants,
            "claim": {"users": users},
            "from": [h] if h is not None and assumed and assume_as == "assert" else []}


def instance(text: str, formula: S.Expr, below: dict) -> dict:
    """Rule W: the instance `formula` (described by `text`) implies the formula of the node;
    `below` proves the instance."""
    return {"rule": "W", "instance": {"text": text, "formula": expr_json(formula)},
            "claim": dict(below["claim"]), "from": [below]}


def fewer(users: int, below: dict) -> dict:
    """Rule D: from a proof with more users (or from some number on), `users` users."""
    return {"rule": "D", "claim": {"users": users}, "from": [below]}


def combined(users: int, below: dict) -> dict:
    """Rule C: from a proof for every n >= L, with L <= users, `users` users."""
    return {"rule": "C", "claim": {"users": users}, "from": [below]}


def every(below: List[dict]) -> dict:
    """Rule A: a proof for every n >= L and proofs for the m < L (or Cor. 7.8)."""
    return {"rule": "A", "claim": {"all": True}, "from": list(below)}


def nodes(root: dict, path: str = "1"):
    """The nodes of a derivation with their paths ("1", "1.1", ...), depth first."""
    yield path, root
    for i, child in enumerate(root.get("from", []), 1):
        yield from nodes(child, f"{path}.{i}")


# ---------------------------------------------------------------------------- built-in facts

def builtin_properties(program: S.Program, ghost_sums: bool) -> List[S.Property]:
    """The built-in facts that the checks assume (`Checks.axioms` and `Checks.defaults`), as
    unguarded invariants (`invariants.UNGUARDED`): the balances are nonnegative; the fields of
    a contract not constructed have their default values, and so have the sums of its maps
    (with ghost sums); and constructed_C -> constructed_D for the order of construction
    (`Checks.construction_order`)."""
    from .encode_trans import summed_maps
    from .invariants import UNGUARDED, Checks
    amount = program.balance_type
    real = amount == S.REAL

    def zero(t: S.Type) -> S.Expr:
        return S.RealLit(Fraction(0)) if t == S.REAL else S.IntLit(0)

    def default(t: S.Type) -> S.Expr:
        return {S.BOOL: S.BoolLit(False), S.ADDRESS: S.NullLit()}.get(t) or zero(t)

    a = S.QVar("a", S.ADDRESS)
    out: List[S.Property] = []
    balances = S.Quant("forall", "a", S.ADDRESS,
                       S.BinOp(">=", S.Index(S.Balance(), a), zero(amount), real=real),
                       nullable=True)
    out.append(S.Property(f"{BUILTIN}_balances{UNGUARDED}", balances, invariant=True))
    ghosts = set(summed_maps(program)) if ghost_sums else set()
    for c in program.contracts:
        parts: List[S.Expr] = []
        for f in c.fields:
            if isinstance(f.type, S.MapType):
                v = f.type.value
                parts.append(S.Quant("forall", "a", S.ADDRESS,
                                     S.BinOp("==", S.Index(S.Field(c.name, f.name), a),
                                             default(v), real=v == S.REAL), nullable=True))
                if (c.name, f.name) in ghosts:
                    parts.append(S.BinOp("==", S.SumMap(S.Field(c.name, f.name)),
                                         zero(S.REAL if v == S.REAL else S.INT),
                                         real=v == S.REAL))
            else:
                parts.append(S.BinOp("==", S.Field(c.name, f.name), default(f.type),
                                     real=f.type == S.REAL))
        if not parts:
            continue
        body = parts[0]
        for p in parts[1:]:
            body = S.BinOp("&&", body, p)
        out.append(S.Property(f"{BUILTIN}_defaults_{c.name}{UNGUARDED}",
                              S.BinOp("->", S.UnOp("!", S.Constructed(c.name)), body),
                              invariant=True))
    order = Checks(program, 1, "inline", (), False).construction_order()
    for c, d in order:
        out.append(S.Property(f"{BUILTIN}_order_{c}_{d}{UNGUARDED}",
                              S.BinOp("->", S.Constructed(c), S.Constructed(d)),
                              invariant=True))
    return out


def with_builtin(program: S.Program, ghost_sums: bool) -> Tuple[S.Program, List[str]]:
    """The program with the built-in facts as invariants, and their names."""
    extra = builtin_properties(program, ghost_sums)
    return (S.Program(program.contracts, program.properties + tuple(extra),
                      program.balance_type), [r.name for r in extra])


def builtin_check(checks, names: List[str]) -> str:
    """The program of the obligation: on a free state, the built-in facts `names` (formulas of
    the program of `checks`) imply the axioms and the defaults that the checks assume."""
    from .invariants import ST
    s = L.Var("s")
    goal = L.op("=>", checks._conj(names, s),
                L.conj([checks._conj(checks.axioms, s), checks.defaults(s)]))
    node = L.Function("main", [("s", ST)], [], properties=[("builtin", goal)],
                      comment="the built-in facts, as formulas, imply those of the encoding")
    return checks._render(checks._program(), node)


# ---------------------------------------------------------------------------- obligations

class _Houdinis:
    """The Houdinis of the rules H of a derivation, made again from their candidates."""

    def __init__(self, program: S.Program, encoding: dict):
        self.program, self.encoding = program, encoding
        self.made: Dict[tuple, object] = {}

    def of(self, h: dict):
        from .verify import _Invariants
        key = (h["parameterized"], h["base_users"], h["user_invariants"], tuple(h["generated"]))
        if key not in self.made:
            invs = _Invariants.make(self.program, h["base_users"], self.encoding["mode"],
                                    tuple(self.encoding["expand"]), True, h["user_invariants"],
                                    h["parameterized"], names=list(h["generated"]))
            missing = sorted(set(h["generated"]) - invs.generated)
            if missing:
                raise ValueError(f"no generated candidates named {missing}")
            self.made[key] = invs
        return self.made[key]


def _users(checks) -> int:
    return checks.enc.system.n_users


def obligation_files(cert: dict, program: S.Program, prop: S.Property
                     ) -> Tuple[List[Tuple[str, str, dict]], Dict[str, dict]]:
    """The obligations of a proof certificate, (file name, content, entry), the entry with
    the path of its node ("node"); and facts that the checker needs, by node path: for H,
    the users of its checks; for F, the count of its check (`Checks.property_count`); for I
    and W, nothing (computed by the checker from the formulas)."""
    from .verify import lustre_for, proved_formulas
    enc = cert["encoding"]
    houdinis = _Houdinis(program, enc)
    files: List[Tuple[str, str, dict]] = []
    facts: Dict[str, dict] = {}

    def add(content: str, entry: dict) -> None:
        ext = "smt2" if entry["kind"] == "smt2" else "lus"
        files.append((f"{len(files) + 1}.{ext}", content, entry))

    def houdini_obligations(node: dict, path: str, uses: frozenset) -> None:
        """Rule H: the step of each procedure for its invariants (if any) and the initiation
        of the unguarded ones, as Houdini checked them, which give its claim: with
        `base_users` users, or, in parameterized mode, from the largest of their numbers of
        users (their cutoffs) on. Then the built-in facts as formulas (`with_builtin`): their
        initiation and steps (by induction, they hold in every reachable state), with the
        users of the claim, or in parameterized mode with each number of users from that of
        the claim to the cutoff of the check (the check with its cutoff holds from it on,
        the others for their own number); and, with each number of users of these checks and
        of those of the parent (`uses`), their implication of the facts that the checks
        assume (`builtin_check`)."""
        from .invariants import UNGUARDED, Checks
        invs = houdinis.of(node)
        names = list(node["invariants"])
        unknown = [n for n in names if n not in invs.checks.candidates]
        if unknown:
            raise ValueError(f"no candidates named {unknown}")
        param, base_users = node["parameterized"], node["base_users"]
        own: List[int] = []
        if names:
            for lus, c, p, checks in invs._steps(names):
                own.append(_users(checks))
                add(lus, {"kind": "lus", "expected": "valid", "properties": ["step"],
                          "node": path, "users": _users(checks),
                          "claim": f"the invariants of node {path} hold after any call of"
                                   f" {c.name}.{p.name} from a state where they and the"
                                   f" built-in facts hold ({_users(checks)} users)"})
        groups: Dict[int, List[str]] = {}
        for n in names:
            if n.endswith(UNGUARDED):
                groups.setdefault(invs._initiation_users(n), []).append(n)
        for u, group in sorted(groups.items()):
            own.append(u)
            lus, about = invs.checks_for(u).initiation_check(group)
            add(lus, {"kind": "lus", "expected": "valid", "properties": sorted(about),
                      "node": path, "users": u,
                      "claim": f"{', '.join(group)} hold in the initial states ({u} users)"})
        low = max([1] + own) if param else base_users
        bprog, bnames = with_builtin(invs.checks.program, param)
        made: Dict[int, object] = {}

        def bchecks(u: int):
            if u not in made:
                made[u] = Checks(bprog, u, enc["mode"], tuple(enc["expand"]), param)
            return made[u]

        def span(k: int) -> List[int]:
            if not param:
                return [base_users]
            k = max(1, k)
            return [k] if k <= low else list(range(low, k + 1))

        base = bchecks(base_users)
        starts: Dict[int, List[str]] = {}
        for n in bnames:
            for u in span(base.initiation_count(n)):
                starts.setdefault(u, []).append(n)
        for u, group in sorted(starts.items()):
            lus, about = bchecks(u).initiation_check(group)
            add(lus, {"kind": "lus", "expected": "valid", "properties": sorted(about),
                      "node": path, "users": u,
                      "claim": f"the built-in facts hold in the initial states ({u} users)"})
        for c, p in base.enc.system.methods:
            for u in span(base.step_count(bnames, c, p)):
                [(lus, _, _)] = bchecks(u).step_conj_checks(bnames, only=(c, p))
                add(lus, {"kind": "lus", "expected": "valid", "properties": ["step"],
                          "node": path, "users": u,
                          "claim": f"the built-in facts hold after any call of"
                                   f" {c.name}.{p.name} from a state where they hold ({u}"
                                   f" users)"})
        for u in sorted(set(own) | set(uses) | {low}):
            add(builtin_check(bchecks(u), bnames),
                {"kind": "lus", "expected": "valid", "properties": ["builtin"],
                 "node": path, "users": u,
                 "claim": f"the built-in facts, as formulas, imply those that the checks"
                          f" assume ({u} users)"})
        facts[path] = {"users": low, "candidates": sorted(invs.checks.candidates),
                       "axioms": list(invs.checks.axioms),
                       "formulas": formulas(invs.checks.program, names)}

    def visit(node: dict, path: str, formula: S.Property, uses: frozenset = frozenset()
              ) -> None:
        """The obligations of the node at `path`, about `formula`; for a rule H, `uses` are
        the numbers of users of the checks of its parent, which assume its facts."""
        rule = node["rule"]
        if rule == "H":
            houdini_obligations(node, path, uses)
        elif rule == "F":
            [h] = node["from"]
            invs = houdinis.of(h)
            premises = list(node["premises"])
            unknown = [n for n in premises if n not in invs.checks.candidates]
            if unknown:
                raise ValueError(f"no candidates named {unknown}")
            ws = invs.checks.witness_maps(premises, formula) if node["witnesses"] else []
            checks = invs.checks_for(node["users"])
            count = invs.checks.property_count(premises, formula, ws) if h["parameterized"] \
                else None
            facts[path] = {"count": count}
            what = f"{formula.name} holds on every state of {node['users']} users where" \
                   f" {', '.join(premises) or 'the built-in facts'} hold"
            if node["check"] == "kind2":
                lus, names = checks.property_check(formula, premises, node["split"], ws)
                add(lus, {"kind": "lus", "expected": "valid", "properties": names,
                          "node": path, "users": node["users"], "solver": node["solver"],
                          "claim": what})
            else:
                names, parts = checks.property_goals(formula, premises, True, ws)
                for name, query in zip(names, checks.direct_queries(parts)):
                    cases = query.cases if hasattr(query, "cases") else [({}, query)]
                    for fixed, q in cases:
                        add(q.smtlib(), {"kind": "smt2", "expected": "unsat", "node": path,
                                         "users": node["users"],
                                         "claim": f"{what}: case {name}"
                                                  + (f", {fixed}" if fixed else "")})
        elif rule == "K":
            assumed = (proved_formulas(program, node["user_invariants"], node["assumed"])
                       if node["assumed"] else [])
            lus = lustre_for(program, formula, node["users"], enc["mode"],
                             tuple(enc["expand"]), lemmas=node["lemmas"],
                             ghost_sums=node["ghost_sums"], assumed=assumed,
                             assume_as=node["assume_as"])
            add(lus, {"kind": "lus", "expected": "valid", "properties": [formula.name],
                      "node": path, "users": node["users"], "solver": node["solver"],
                      "engine": node["engine"], "transition_system": True,
                      "claim": f"{formula.name} holds in every reachable state of the system"
                               f" with {node['users']} users"})
        for i, child in enumerate(node.get("from", []), 1):
            below = formula
            if rule == "W":
                below = S.Property(f"{prop.name}__instance", expr_of(
                    node["instance"]["formula"]), None, prop.pos)
            visit(child, f"{path}.{i}", below,
                  frozenset([node["users"]]) if rule in ("F", "K") else frozenset())

    visit(cert["derivation"], "1", prop)
    return files, facts


# ---------------------------------------------------------------------------- summaries

def summary_lines(root: dict, files: List[dict]) -> List[str]:
    """The derivation as an indented tree, with the obligations of each node."""
    by_node: Dict[str, List[str]] = {}
    for e in files:
        by_node.setdefault(e["node"], []).append(e["file"].split("/")[-1])
    out = []
    for path, node in nodes(root):
        depth = path.count(".")
        rule = node["rule"]
        what = {
            "H": lambda n: (f"Houdini: {len(n['invariants'])} invariants"
                            + (f" ({', '.join(n['invariants'])})" if n["invariants"] else "")
                            + " and the built-in facts"),
            "F": lambda n: (f"free state, {_users_text(n['users'])}, premises"
                            f" {', '.join(n['premises']) or '(none)'}"
                            + (", split into cases" if n["split"] else "")
                            + (", witness premises" if n["witnesses"] else "")
                            + f", {n['check']} ({n['solver']})"),
            "I": lambda n: "the property is one of the invariants",
            "K": lambda n: (f"Kind 2 on the transition system with {_users_text(n['users'])}"
                            f" ({n['engine']}, {n['solver']})"
                            + (", the invariants of Houdini asserted" if n["from"] else "")),
            "W": lambda n: f"the instance {n['instance']['text']} implies the formula",
            "D": lambda n: "fewer users (Cor. 7.8)",
            "C": lambda n: "a proof from L on (Prop. 7.9)",
            "A": lambda n: "every number of users (Lemma 7.11)",
        }[rule](node)
        files_ = by_node.get(path, [])
        out.append(f"{'  ' * depth}{path} {rule}: {what}; {claim_text(node['claim'])}"
                   + (f"; obligations {', '.join(files_)}" if files_ else ""))
        for name, text in node.get("formulas", {}).items():
            out.append(f"{'  ' * (depth + 2)}{name}: {text}")
    return out


def _users_text(n: int) -> str:
    return f"{n} user" if n == 1 else f"{n} users"
