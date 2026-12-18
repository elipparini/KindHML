// Crafted (2026-12-18, certificates, Phase 1): the contract of tests/test_split.py as a file.
pragma balance real;

contract C {
    real x;
    mapping (address => real) d;
    int last;

    constructor() { }

    function put(real v) public { require(v > 0); d[msg.sender] += v; x = x + v; }
    function take(real v) public {
        require(v > 0 && d[msg.sender] >= v);
        if (block.number > last) { last = block.number; }
        d[msg.sender] -= v; x = x - v;
    }
    function give(address to, real v) public {
        require(v > 0 && d[msg.sender] >= v); d[msg.sender] -= v; d[to] += v;
    }
}
contract D {
    real y;
    constructor() { }
    function poke(real v) public { y = v; }
}
property Can_take {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists f : method . exists args : calldataargs .
    << a : C.f(args) >> C.d[a] < old(C.d[a])
}
property Can_take_five {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists f : method . exists args : calldataargs .
    << a : C.f(args) >> C.d[a] < old(C.d[a]) - 5
}
property Two_takes {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists f : method . exists args : calldataargs . exists g : method .
    exists args2 : calldataargs .
    << a : C.f(args) >> << a : C.g(args2) >> C.d[a] < old(old(C.d[a])) - 5
}
property No_loss_of_others {
    forall a : address . forall b : address . forall f : method .
    forall args : calldataargs .
    (is_EOA(a) && a != b) -> << a : C.f(args) >> C.d[b] >= old(C.d[b])
}
property Moves_keep_others {
    forall a : address . forall b : address . forall f : method .
    forall args : calldataargs .
    ((f == C.put || f == C.give) && is_EOA(a) && a != b) ->
    << a : C.f(args) >> C.d[b] >= old(C.d[b])
}
property Shared_record_holds {
    forall a : address . forall f : method . forall g : method .
    forall args : calldataargs .
    is_EOA(a) -> ((<< a : C.f(args) >> C.d[a] >= 0) && (<< a : D.g(args) >> C.x >= 0))
}
property Shared_record_fails {
    forall a : address . forall f : method . forall g : method .
    forall args : calldataargs .
    is_EOA(a) -> ((<< a : C.f(args) >> C.d[a] >= 0) && (<< a : D.g(args) >> D.y <= 5))
}
property No_gain_of_others {
    forall a : address . forall b : address . forall f : method .
    forall args : calldataargs .
    (is_EOA(a) && a != b) -> << a : C.f(args) >> C.d[b] <= old(C.d[b])
}
