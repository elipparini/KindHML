// variant: Lending uses the price of the previous block. The AMM sends its price to Lending only
// at the first swap of a block, before the swap changes the reserves (as the price oracle of
// Uniswap v2), so that no swap moves the price of Lending within the block where it happens.
// Lending protocol whose price oracle is a constant-product AMM: three contracts.
// Tokens holds the ledgers of the two tokens T0, T1 (an ERC20 pair); the AMM and Lending move
// the tokens of their users, as with an unlimited allowance. The AMM is the one of
// contracts/amm-simple-real and Lending the one of contracts/lending-simple-real, with their
// tokens in Tokens. The price p1 of T1 in Lending is the spot price r0 / r1 of the AMM. A
// contract cannot read the fields of another one, so the AMM pushes its price to Lending
// (setPrice, which only the AMM can call) whenever its reserves change. The call graph
// AMM -> Tokens, AMM -> Lending, Lending -> Tokens is acyclic. The constructor of the AMM
// calls Tokens and Lending, so the AMM is created last. Every user can move the price of
// Lending with a swap (price manipulation).
pragma balance real;

contract Tokens {
    mapping (address => real) t0;       // wallets
    mapping (address => real) t1;

    constructor(real s0, real s1) {
        require(s0 > 0 && s1 > 0);
        t0[msg.sender] = s0;
        t1[msg.sender] = s1;
    }

    function transfer0(address to, real n) public {
        require(n > 0 && t0[msg.sender] >= n);
        t0[msg.sender] -= n;
        t0[to] += n;
    }

    function transfer1(address to, real n) public {
        require(n > 0 && t1[msg.sender] >= n);
        t1[msg.sender] -= n;
        t1[to] += n;
    }

    // the protocols move the tokens of their users
    function move0(address from, address to, real n) public {
        require(msg.sender == AMM || msg.sender == Lending);
        require(n >= 0 && t0[from] >= n);
        t0[from] -= n;
        t0[to] += n;
    }

    function move1(address from, address to, real n) public {
        require(msg.sender == AMM || msg.sender == Lending);
        require(n >= 0 && t1[from] >= n);
        t1[from] -= n;
        t1[to] += n;
    }
}

contract AMM {
    real r0;                            // reserves
    real r1;
    real out0;                          // amounts paid by the last swap
    real out1;
    int lastBlock;                      // the last block in which the AMM sent its price

    // the deployer provides the initial reserves
    constructor(real x0, real x1) {
        require(x0 > 0 && x1 > 0);
        r0 = x0;
        r1 = x1;
        Tokens.move0(msg.sender, address(this), x0);
        Tokens.move1(msg.sender, address(this), x1);
        lastBlock = block.number;
        Lending.setPrice(x0 / x1);
    }

    // sells x tokens T0 for at least ymin tokens T1
    function swap0(real x, real ymin) public {
        require(x > 0);
        if (block.number > lastBlock) {      // the first swap of the block
            lastBlock = block.number;
            Lending.setPrice(r0 / r1);
        }
        out1 = x * r1 / (r0 + x);
        require(out1 >= ymin);
        r0 += x;
        r1 -= out1;
        Tokens.move0(msg.sender, address(this), x);
        Tokens.move1(address(this), msg.sender, out1);
    }

    // sells x tokens T1 for at least ymin tokens T0
    function swap1(real x, real ymin) public {
        require(x > 0);
        if (block.number > lastBlock) {      // the first swap of the block
            lastBlock = block.number;
            Lending.setPrice(r0 / r1);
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
    real p1;                            // price of T1: the spot price of the AMM
    real res0;                          // reserves of T0
    mapping (address => real) c0;       // deposits of T0
    mapping (address => real) c1;       // collateral in T1
    mapping (address => real) debt;     // debts in T0
    real amt;                           // temporary

    // the AMM sets the price when it is created
    constructor() {
        p1 = 1;
    }

    function deposit0(real v) public {
        require(v > 0);
        c0[msg.sender] += v;
        res0 += v;
        Tokens.move0(msg.sender, address(this), v);
    }

    function redeem0(real v) public {
        require(v > 0 && c0[msg.sender] >= v && res0 >= v);
        c0[msg.sender] -= v;
        res0 -= v;
        Tokens.move0(address(this), msg.sender, v);
        require((c0[msg.sender] + c1[msg.sender] * p1) * 0.8 >= debt[msg.sender]);
    }

    function deposit1(real v) public {
        require(v > 0);
        c1[msg.sender] += v;
        Tokens.move1(msg.sender, address(this), v);
    }

    function redeem1(real v) public {
        require(v > 0 && c1[msg.sender] >= v);
        c1[msg.sender] -= v;
        Tokens.move1(address(this), msg.sender, v);
        require((c0[msg.sender] + c1[msg.sender] * p1) * 0.8 >= debt[msg.sender]);
    }

    function borrow(real v) public {
        require(v > 0 && res0 >= v);
        res0 -= v;
        debt[msg.sender] += v;
        Tokens.move0(address(this), msg.sender, v);
        require((c0[msg.sender] + c1[msg.sender] * p1) * 0.8 >= debt[msg.sender]);
    }

    function repay(real v) public {
        require(v > 0 && debt[msg.sender] >= v);
        res0 += v;
        debt[msg.sender] -= v;
        Tokens.move0(msg.sender, address(this), v);
    }

    // repays v of the debt of b, and seizes collateral of b worth 1.1 * v
    function liquidate(address b, real v) public {
        require(msg.sender != b && v > 0 && debt[b] >= v);
        require((c0[b] + c1[b] * p1) * 0.8 < debt[b]);
        amt = 1.1 * v / p1;
        require(c1[b] >= amt);
        res0 += v;
        debt[b] -= v;
        c1[b] -= amt;
        c1[msg.sender] += amt;
        Tokens.move0(msg.sender, address(this), v);
        require((c0[b] + c1[b] * p1) * 0.8 <= debt[b]);
    }

    function setPrice(real p) public {
        require(msg.sender == AMM && p > 0);
        p1 = p;
    }
}
