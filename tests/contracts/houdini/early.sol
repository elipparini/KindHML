// Crafted (2026-12-03, tests/test_houdini_rounds.py): the proof task does not wait for Houdini.
// Diff holds on every state, so its check on a free state needs no invariant; Nonnegative
// needs the invariant x >= 0, found by Houdini.

contract C {
    int x;
    int y;

    constructor() {
        x = 0;
        y = 0;
    }

    function inc(int v) public {
        require(v > 0);
        x += v;
        y += v;
    }
}

// @groundtruth: True
property Diff {
    forall u : address . forall v : int . << u : C.inc(v) >> (x - y == old(x) - old(y))
}

// @groundtruth: True
property Nonnegative { x >= 0 }
