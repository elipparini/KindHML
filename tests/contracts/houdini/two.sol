// Crafted (2026-11-09, tests/test_houdini_rounds.py): Houdini is one of the tasks of the
// checks, not a phase before them; its progress outlives the workers of a check and serves
// the next properties of the file.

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

// @groundtruth: False
property Small { x < 3 }

// @groundtruth: True
property Nonnegative { x >= 0 }
