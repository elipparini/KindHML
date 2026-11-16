// Crafted (2026-11-09, verify._rounds, PENDING_SHARE): most reachable states violate the
// property, so every search of the fuzzer finds new candidates (tests/test_fuzz_pending.py).

contract C {
    int x;

    constructor() {
        x = 0;
    }

    function inc(int v) public {
        require(v > 0);
        x += v;
    }
}

// @groundtruth: False
property Small { x < 3 }
