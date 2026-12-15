"""Exact checks by enumeration (`enumeration.py`, step 5 of the techniques of 2026-12-14): at
the states of the fuzzer, the enumeration agrees with the bounded evaluation over a domain that
covers every bound of the calls (so that both are exact), and gives no answer where its lemmas
do not apply."""

from kindhml import enumeration as E
from kindhml import syntax as S
from kindhml.builder import parse
from kindhml.fuzz import Fuzzer
from kindhml.model import System
from kindhml.reference import FormulaEvaluator
from kindhml.typecheck import check

SWAP = """
contract P {
    mapping (address => int) t0;
    mapping (address => int) t1;
    int r0;
    int r1;
    int out;

    constructor() { r0 = 3; r1 = 2; }

    function mint(int v) public {
        require(v > 0 && v <= 2);
        t0[msg.sender] += v;
        t1[msg.sender] += v;
    }

    function swap0(int x, int ymin) public {
        require(x > 0 && t0[msg.sender] >= x);
        out = x * r1 / (r0 + x);
        require(out >= ymin);
        r0 += x;
        r1 -= out;
        t0[msg.sender] -= x;
        t1[msg.sender] += out;
    }

    function swap1(int x, int ymin) public {
        require(x > 0 && t1[msg.sender] >= x);
        out = x * r0 / (r1 + x);
        require(ymin <= out);
        r1 += x;
        r0 -= out;
        t1[msg.sender] -= x;
        t0[msg.sender] += out;
    }
}
property Gain {
    exists a : address . is_EOA(a) &&
    exists x : int . exists y : int . << a : P.swap0(x, y) >> P.t1[a] >= old(P.t1[a]) + 1
}
property Round_trip {
    forall a : address . is_EOA(a) ->
    exists x : int . exists v : int . << a : P.swap0(x, 0) >> << a : P.swap1(v, 0) >>
        P.t0[a] + P.t1[a] > old(old(P.t0[a] + P.t1[a]))
}
property Product {
    forall a : address . forall x : int . forall y : int .
    << a : P.swap0(x, y) >> P.r0 * P.r1 >= old(P.r0 * P.r1)
}
property Always_runs {
    forall a : address . is_EOA(a) ->
    forall x : int . forall y : int . << a : P.swap0(x, y) >> !lastReverted
}
property Reverts_with_tokens {
    exists a : address . is_EOA(a) &&
    exists x : int . exists y : int . << a : P.swap0(x, y) >> (lastReverted && P.t0[a] > 1)
}
"""

ARGS = """
contract C {
    mapping (address => int) t;
    int n;

    constructor() { }

    function mint(int v) public { require(v > 0 && v <= 2); t[msg.sender] += v; }
    function burn(int v) public { require(v > 0 && t[msg.sender] >= v); t[msg.sender] -= v; n += v; }
    function take(uint k) public { require(k >= 0); n += 1; }
}
property Burn_some {
    exists a : address . is_EOA(a) &&
    exists f : method . exists g : calldataargs . << a : C.f(g) >> C.n >= old(C.n) + 2
}
property Revert_int {
    forall a : address . is_EOA(a) -> exists x : int . << a : C.take(x) >> lastReverted
}
property Revert_uint {
    forall a : address . is_EOA(a) -> exists x : uint . << a : C.take(x) >> lastReverted
}
"""

LIMITS = """
contract L {
    mapping (address => int) t;
    int n;

    constructor() { }

    function mint(int v) public { require(v > 0 && v <= 2); t[msg.sender] += v; }
    function branch(int x) public { require(x > 0 && t[msg.sender] >= x); if (x > 1) { n = 1; } }
    function store(int x, int y) public { require(x > 0 && t[msg.sender] >= x); n = y; }
}
property Branch {
    forall a : address . is_EOA(a) -> exists x : int . << a : L.branch(x) >> L.n == 7
}
property Store {
    forall a : address . is_EOA(a) -> exists x : int . exists y : int . << a : L.store(x, y) >> L.n == 7
}
"""


def program(source: str):
    return check(parse(source))[0]


def states(prog, users: int, n: int):
    """The states of the first n random traces, with every contract constructed."""
    f = Fuzzer(System.make(prog, users), "enum")
    out = []
    for i in range(n):
        out += [st for _, st in f.traces(f"s{i}") if all(st.constructed.values())]
    return out


def bounded(prog, system, prop, st) -> bool:
    """The property by the bounded evaluation over every integer from -1 to twice the largest
    number of the state plus 2: it covers the bounds of the calls, also after a first swap
    (holdings at most doubled), and a value above each."""
    nums = [abs(v) for v in st.fields.values() if isinstance(v, int)]
    nums += [abs(x) for v in st.fields.values() if isinstance(v, dict)
             for x in v.values() if isinstance(x, int)]
    top = 2 * max(nums, default=0) + 2
    return FormulaEvaluator(system, range(-1, top + 1)).holds(prop.formula, [st])


def agree(source: str, names, users: int = 2, n: int = 12):
    prog = program(source)
    system = System.make(prog, users)
    for name in names:
        prop = prog.prop(name)
        f = E.prepare(prog, prop)
        assert f is not None, name
        seen = set()
        for st in states(prog, users, n):
            got, _ = E.evaluate(f, system, st)
            assert got is not None, name
            assert got == bounded(prog, system, prop, st), name
            seen.add(got)
        yield name, seen


def test_enumeration_agrees_with_the_bounded_evaluation():
    seen = dict(agree(SWAP, ["Gain", "Round_trip", "Product", "Always_runs",
                             "Reverts_with_tokens"]))
    # the states give both values where the property depends on them
    assert seen["Gain"] == {False, True}
    assert seen["Reverts_with_tokens"] == {False, True}
    assert seen["Product"] == {True}
    assert seen["Always_runs"] == {False}


def test_calldataargs_and_the_domain_of_the_variable():
    seen = dict(agree(ARGS, ["Burn_some", "Revert_int", "Revert_uint"], n=20))
    assert seen["Burn_some"] == {False, True}
    # take(k) reverts only for k < 0: some call reverts for an int variable, none for a uint
    assert seen["Revert_int"] == {True}
    assert seen["Revert_uint"] == {False}


def test_quantifiers_move_to_their_calls():
    prog = program(SWAP)
    f = E.prepare(prog, prog.prop("Round_trip"))
    body = f.body.right                         # forall a . is_EOA(a) -> ...
    assert isinstance(body, S.Quant) and body.var == "x"
    first = body.body
    assert isinstance(first, S.Modal) and isinstance(first.body, S.Quant)
    assert first.body.var == "v" and isinstance(first.body.body, S.Modal)


def test_no_answer_where_the_lemmas_do_not_apply():
    prog = program(LIMITS)
    system = System.make(prog, 2)
    for name in ("Branch", "Store"):
        f = E.prepare(prog, prog.prop(name))
        assert f is not None
        answers = {E.evaluate(f, system, st)[0] for st in states(prog, 2, 12)}
        # an argument that reaches a branch (Branch: at every state, since the branch comes
        # before the bound is known), or a guard that is stored (Store: once a user holds
        # tokens; otherwise every call reverts, and the answer is exact)
        assert None in answers, name
        assert answers <= {None, False}, name


def test_not_prepared_for_real_programs_or_without_calls():
    real = program("""
    contract R {
        real x;
        constructor() { }
        function set(real v) public { x = v; }
    }
    property Q { forall a : address . exists v : real . << a : R.set(v) >> R.x > 1.0 }
    """)
    assert E.prepare(real, real.prop("Q")) is None
    prog = program(SWAP)
    assert E.prepare(prog, S.Property("Plain", prog.prop("Product").formula.body.body.body.body)) \
        is None


def test_the_limit_of_cases_gives_no_answer():
    prog = program(SWAP)
    system = System.make(prog, 2)
    f = E.prepare(prog, prog.prop("Round_trip"))
    rich = [st for st in states(prog, 2, 20)
            if max(st.fields[("P", "t0")].values()) >= 2]
    assert rich
    small = [E.evaluate(f, system, st, limit=2)[0] for st in rich]
    for st, got in zip(rich, small):
        full, _ = E.evaluate(f, system, st)
        assert full is not None and got in (None, full)
    assert None in small
