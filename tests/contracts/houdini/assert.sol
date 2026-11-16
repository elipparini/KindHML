// Crafted (2026-11-09, tests/test_kind2_invariants.py): the invariants proved by Houdini in
// the program of Kind 2 on the transition system (--kind2_invariants). NotMinusOne is not
// k-inductive for any k (from total = -1 - k, k deposits of 1 reach -1), and holds in every
// state that satisfies Pos.

contract C {
    mapping (address => int) d;
    int total;

    constructor() {
        total = 0;
    }

    function dep(int v) public {
        require(v > 0);
        d[msg.sender] += v;
        total += v;
    }

    function wd(int v) public {
        require(v > 0 && v <= d[msg.sender]);
        d[msg.sender] -= v;
        total -= v;
    }
}

invariant Entries { forall a : address . d[a] >= 0 }

invariant Total { sum(d) == total }

invariant Pos { total >= 0 }

// @groundtruth: True
property NotMinusOne { total != -1 }

// @groundtruth: False
property Small { total < 3 }
