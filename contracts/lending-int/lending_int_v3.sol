// mutation: borrow checks the health of the borrower before adding the debt
// version: integer amounts, as in Solidity (fixed point: the exchange rate xr0 and the
// interest index idx are scaled by 1000; divisions round down)
// Lending protocol in the style of Aave and Compound, after the model of
// M. Bartoletti, E. Lipparini, "A theory of Lending Protocols in DeFi" (arXiv 2506.15295),
// and the use case of https://github.com/bitbart/contracts-verification-benchmark (FC26).
// See ../lending-real/lending_real.sol for the description; here a is healthy if
// (c0[a] * xr0 / 1000 + c1[a] * p1) * 4 >= sdebt[a] * idx / 1000 * 5.

contract Lending {
    address oracle;
    int p1;                             // price of T1
    mapping (address => int) w0;        // wallets
    mapping (address => int) w1;
    int res0;                           // reserves of T0
    mapping (address => int) c0;        // credits in T0
    int sc0;                            // total credits
    int xr0;                            // exchange rate of the credits (x 1000)
    mapping (address => int) c1;        // collateral in T1
    mapping (address => int) sdebt;     // scaled debts in T0
    int ssdebt;                         // total scaled debt
    int idx;                            // interest index (x 1000)
    int amt;                            // temporary

    constructor(address oracle_, int s0, int s1, int p) {
        require(s0 > 0 && s1 > 0 && p > 0);
        oracle = oracle_;
        p1 = p;
        idx = 1000;
        xr0 = 1000;
        w0[msg.sender] = s0;
        w1[msg.sender] = s1;
    }

    function transfer0(address to, int n) public {
        require(n > 0 && w0[msg.sender] >= n);
        w0[msg.sender] -= n;
        w0[to] += n;
    }

    function transfer1(address to, int n) public {
        require(n > 0 && w1[msg.sender] >= n);
        w1[msg.sender] -= n;
        w1[to] += n;
    }

    function deposit0(int v) public {
        require(v > 0 && w0[msg.sender] >= v);
        c0[msg.sender] += v * 1000 / xr0;
        sc0 += v * 1000 / xr0;
        w0[msg.sender] -= v;
        res0 += v;
    }

    // redeems v credits
    function redeem0(int v) public {
        require(v > 0 && c0[msg.sender] >= v);
        amt = v * xr0 / 1000;
        require(res0 >= amt);
        c0[msg.sender] -= v;
        sc0 -= v;
        res0 -= amt;
        w0[msg.sender] += amt;
        if (sc0 == 0) { xr0 = 1000; }
        require((c0[msg.sender] * xr0 / 1000 + c1[msg.sender] * p1) * 4
                >= sdebt[msg.sender] * idx / 1000 * 5);
    }

    function deposit1(int v) public {
        require(v > 0 && w1[msg.sender] >= v);
        w1[msg.sender] -= v;
        c1[msg.sender] += v;
    }

    function redeem1(int v) public {
        require(v > 0 && c1[msg.sender] >= v);
        c1[msg.sender] -= v;
        w1[msg.sender] += v;
        require((c0[msg.sender] * xr0 / 1000 + c1[msg.sender] * p1) * 4
                >= sdebt[msg.sender] * idx / 1000 * 5);
    }

    function borrow(int v) public {
        require(v > 0 && res0 >= v);
        require((c0[msg.sender] * xr0 / 1000 + c1[msg.sender] * p1) * 4
                >= sdebt[msg.sender] * idx / 1000 * 5);
        res0 -= v;
        sdebt[msg.sender] += v * 1000 / idx;
        ssdebt += v * 1000 / idx;
        w0[msg.sender] += v;
    }

    function repay(int v) public {
        require(v > 0 && w0[msg.sender] >= v && sdebt[msg.sender] * idx / 1000 >= v);
        w0[msg.sender] -= v;
        res0 += v;
        sdebt[msg.sender] -= v * 1000 / idx;
        ssdebt -= v * 1000 / idx;
    }

    // repays v of the debt of b, and seizes collateral of b worth 1.1 * v
    function liquidate(address b, int v) public {
        require(msg.sender != b && v > 0 && w0[msg.sender] >= v
                && sdebt[b] * idx / 1000 >= v);
        require((c0[b] * xr0 / 1000 + c1[b] * p1) * 4 < sdebt[b] * idx / 1000 * 5);
        amt = 11 * v / (10 * p1);
        require(c1[b] >= amt);
        w0[msg.sender] -= v;
        res0 += v;
        sdebt[b] -= v * 1000 / idx;
        ssdebt -= v * 1000 / idx;
        c1[b] -= amt;
        c1[msg.sender] += amt;
        require((c0[b] * xr0 / 1000 + c1[b] * p1) * 4 <= sdebt[b] * idx / 1000 * 5);
    }

    function accrue() public {
        require(msg.sender == oracle);
        idx = idx * 11 / 10;
        if (sc0 > 0) { xr0 = (res0 + ssdebt * idx / 1000) * 1000 / sc0; }
    }

    function setPrice(int p) public {
        require(msg.sender == oracle && p > 0);
        p1 = p;
    }
}

// ------------------------------------------------------------------ invariants
