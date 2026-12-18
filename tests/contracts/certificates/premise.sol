// Crafted (2026-12-18, certificates, Phase 1): the contract of tests/test_premise_completion.py as a file.
contract C {
    int n;
    int m;
    mapping (address => int) t;

    constructor() { }

    function set(int v) public { require(v > 0); n = v; }
    function give(address to, int v) public { require(v > 0 && v <= 3); t[to] += v; }
    function bump() public { m = m + 1; }
    function add(int v) public { require(v > 0 && v <= t[msg.sender]); m = m + v; }
}
// @groundtruth: True
property Bump_at_777 {
    forall a : address . (is_EOA(a) && C.n == 777 && C.t[a] > 0) ->
    << a : C.bump() >> C.m > old(C.m)
}
// @groundtruth: False
property Add_six_at_777 {
    forall a : address . (is_EOA(a) && C.n == 777 && C.t[a] > 0) ->
    exists v : int . << a : C.add(v) >> C.m > old(C.m) + 5
}
property Unused_variable {
    forall a : address . forall b : address . (C.t[a] > 0) ->
    << b : C.bump() >> C.m > old(C.m)
}
// @groundtruth: True
property No_premise {
    C.n >= 0
}
