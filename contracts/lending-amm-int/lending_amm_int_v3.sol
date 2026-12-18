// variant: Lending uses the price of the previous block. The AMM sends its price to Lending only
// at the first swap of a block, before the swap changes the reserves (as the price oracle of
// Uniswap v2), so that no swap moves the price of Lending within the block where it happens.
// version: integer amounts, as in Solidity (fixed point: the price p1 is scaled by 1000;
// divisions round down)
// Lending protocol whose price oracle is a constant-product AMM: three contracts, as in
// ../lending-amm-real/lending_amm_real.sol. The AMM pushes p1 = r0 * 1000 / r1 (rounded down;
// it may be 0) to Lending. a is healthy if (c0[a] * 1000 + c1[a] * p1) * 4 >= debt[a] * 5000,
// as in the real version; the roundings are in the swaps, in the price, and in liquidate,
// which seizes 1100 * v / p1 tokens T1 (a liquidation reverts if p1 == 0). Token moves of 0
// are allowed, since a swap may pay nothing.

contract Tokens {
    mapping (address => int) t0;        // wallets
    mapping (address => int) t1;

    constructor(int s0, int s1) {
        require(s0 > 0 && s1 > 0);
        t0[msg.sender] = s0;
        t1[msg.sender] = s1;
    }

    function transfer0(address to, int n) public {
        require(n > 0 && t0[msg.sender] >= n);
        t0[msg.sender] -= n;
        t0[to] += n;
    }

    function transfer1(address to, int n) public {
        require(n > 0 && t1[msg.sender] >= n);
        t1[msg.sender] -= n;
        t1[to] += n;
    }

    // the protocols move the tokens of their users
    function move0(address from, address to, int n) public {
        require(msg.sender == AMM || msg.sender == Lending);
        require(n >= 0 && t0[from] >= n);
        t0[from] -= n;
        t0[to] += n;
    }

    function move1(address from, address to, int n) public {
        require(msg.sender == AMM || msg.sender == Lending);
        require(n >= 0 && t1[from] >= n);
        t1[from] -= n;
        t1[to] += n;
    }
}

contract AMM {
    int r0;                             // reserves
    int r1;
    int out0;                           // amounts paid by the last swap
    int out1;
    int lastBlock;                      // the last block in which the AMM sent its price

    // the deployer provides the initial reserves
    constructor(int x0, int x1) {
        require(x0 > 0 && x1 > 0);
        r0 = x0;
        r1 = x1;
        Tokens.move0(msg.sender, address(this), x0);
        Tokens.move1(msg.sender, address(this), x1);
        lastBlock = block.number;
        Lending.setPrice(x0 * 1000 / x1);
    }

    // sells x tokens T0 for at least ymin tokens T1
    function swap0(int x, int ymin) public {
        require(x > 0 && r0 > 0 && r1 > 0);
        if (block.number > lastBlock) {      // the first swap of the block
            lastBlock = block.number;
            Lending.setPrice(r0 * 1000 / r1);
        }
        out1 = x * r1 / (r0 + x);
        require(out1 >= ymin);
        r0 += x;
        r1 -= out1;
        Tokens.move0(msg.sender, address(this), x);
        Tokens.move1(address(this), msg.sender, out1);
    }

    // sells x tokens T1 for at least ymin tokens T0
    function swap1(int x, int ymin) public {
        require(x > 0 && r0 > 0 && r1 > 0);
        if (block.number > lastBlock) {      // the first swap of the block
            lastBlock = block.number;
            Lending.setPrice(r0 * 1000 / r1);
        }
        out0 = x * r0 / (r1 + x);
        require(out0 >= ymin);
        r1 += x;
        r0 -= out0;
        Tokens.move1(msg.sender, address(this), x);
        Tokens.move0(address(this), msg.sender, out0);
    }
}

contract Lending {
    int p1;                             // price of T1 (x 1000): the spot price of the AMM
    int res0;                           // reserves of T0
    mapping (address => int) c0;        // deposits of T0
    mapping (address => int) c1;        // collateral in T1
    mapping (address => int) debt;      // debts in T0
    int amt;                            // temporary

    // the AMM sets the price when it is created
    constructor() {
        p1 = 1000;
    }

    function deposit0(int v) public {
        require(v > 0);
        c0[msg.sender] += v;
        res0 += v;
        Tokens.move0(msg.sender, address(this), v);
    }

    function redeem0(int v) public {
        require(v > 0 && c0[msg.sender] >= v && res0 >= v);
        c0[msg.sender] -= v;
        res0 -= v;
        Tokens.move0(address(this), msg.sender, v);
        require((c0[msg.sender] * 1000 + c1[msg.sender] * p1) * 4 >= debt[msg.sender] * 5000);
    }

    function deposit1(int v) public {
        require(v > 0);
        c1[msg.sender] += v;
        Tokens.move1(msg.sender, address(this), v);
    }

    function redeem1(int v) public {
        require(v > 0 && c1[msg.sender] >= v);
        c1[msg.sender] -= v;
        Tokens.move1(address(this), msg.sender, v);
        require((c0[msg.sender] * 1000 + c1[msg.sender] * p1) * 4 >= debt[msg.sender] * 5000);
    }

    function borrow(int v) public {
        require(v > 0 && res0 >= v);
        res0 -= v;
        debt[msg.sender] += v;
        Tokens.move0(address(this), msg.sender, v);
        require((c0[msg.sender] * 1000 + c1[msg.sender] * p1) * 4 >= debt[msg.sender] * 5000);
    }

    function repay(int v) public {
        require(v > 0 && debt[msg.sender] >= v);
        res0 += v;
        debt[msg.sender] -= v;
        Tokens.move0(msg.sender, address(this), v);
    }

    // repays v of the debt of b, and seizes collateral of b worth 1.1 * v
    function liquidate(address b, int v) public {
        require(msg.sender != b && v > 0 && debt[b] >= v);
        require((c0[b] * 1000 + c1[b] * p1) * 4 < debt[b] * 5000);
        amt = 1100 * v / p1;
        require(c1[b] >= amt);
        res0 += v;
        debt[b] -= v;
        c1[b] -= amt;
        c1[msg.sender] += amt;
        Tokens.move0(msg.sender, address(this), v);
        require((c0[b] * 1000 + c1[b] * p1) * 4 <= debt[b] * 5000);
    }

    function setPrice(int p) public {
        require(msg.sender == AMM && p >= 0);
        p1 = p;
    }
}
