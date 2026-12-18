// Crafted (2026-12-18, certificates, Phase 1): the contract of tests/test_robustness.py as a file.
pragma balance real;

contract C {
    real r;
    mapping (address => real) d;

    constructor(real x) { require(x > 0); r = x; }

    function deposit(real v) public { require(v > 0); d[msg.sender] += v; }
    function withdraw(real v) public { require(v > 0 && d[msg.sender] >= v); d[msg.sender] -= v; }
}
// @groundtruth: True
property Positive {
    C.r > 0
}
// @groundtruth: True
property Withdrawable {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists v : real . << a : C.withdraw(v) >> C.d[a] < old(C.d[a])
}
// @groundtruth: True
property Not_all {
    forall a : address . (is_EOA(a) && C.d[a] > 0) ->
    exists v : real . << a : C.withdraw(v) >> C.d[a] > 0
}
// @groundtruth: False
property Large_deposits {
    forall a : address . (is_EOA(a) && C.d[a] > 0) -> C.d[a] * 1000 > C.r
}
