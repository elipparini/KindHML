// Crafted (2026-12-14, tests/test_invariants.py): the unguarded variants of the declared
// invariants (`invariants.unguarded_variants`), on the structure of lending-amm. The
// constructor of Pool calls Bank, so Bank is constructed before Pool, and can take deposits
// while Pool is not constructed. Backed is inductive only without its guard (Ledger, Pool and
// Bank constructed): at the step of the constructor of Pool, the guarded candidate says
// nothing about Bank. Positive is false in the initial state (r = 0): its variant fails
// initiation. Either holds initially, and its variant fails at a deposit before Pool is
// constructed; guarded, it is inductive with Positive.

contract Ledger {
    mapping (address => int) t;

    constructor(int s) {
        require(s > 0);
        t[msg.sender] = s;
    }

    function move(address from, address to, int n) public {
        require(msg.sender == Pool || msg.sender == Bank);
        require(n >= 0 && t[from] >= n);
        t[from] -= n;
        t[to] += n;
    }
}

contract Pool {
    int r;

    constructor(int x) {
        require(x > 0);
        r = x;
        Ledger.move(msg.sender, address(this), x);
        Bank.touch();
    }
}

contract Bank {
    int res;

    constructor() {
        res = 0;
    }

    function deposit(int v) public {
        require(v > 0);
        res += v;
        Ledger.move(msg.sender, address(this), v);
    }

    function touch() public {
        require(res >= 0);
    }
}

// @groundtruth: True
invariant Backed { Ledger.t[Pool] >= Pool.r && Ledger.t[Bank] >= Bank.res }

// @groundtruth: True
invariant Positive { Pool.r > 0 }

// @groundtruth: True
invariant Either { Pool.r > 0 || Bank.res == 0 }
