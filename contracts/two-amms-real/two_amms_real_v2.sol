// variant: a fee of 0.3% on the input of swaps in both AMMs, kept in the reserves (Uniswap v2)
// Two constant-product AMMs on the same pair of tokens, whose ledgers are in Tokens: verification
// over several contracts. AMM1 and AMM2 have the swaps of contracts/amm-simple-real (without
// liquidity tokens; the deployer provides the reserves). Only the AMMs can move the tokens of
// others (as with an unlimited allowance). The price of T1 in T0 on AMMi is ri.r0 / ri.r1; when
// T1 is cheaper on AMM1, buying it there and selling it on AMM2 gains T0 (arbitrage).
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

    // the AMMs move the tokens of their users
    function move0(address from, address to, real n) public {
        require(msg.sender == AMM1 || msg.sender == AMM2);
        require(n >= 0 && t0[from] >= n);
        t0[from] -= n;
        t0[to] += n;
    }

    function move1(address from, address to, real n) public {
        require(msg.sender == AMM1 || msg.sender == AMM2);
        require(n >= 0 && t1[from] >= n);
        t1[from] -= n;
        t1[to] += n;
    }
}

contract AMM1 {
    real r0;                            // reserves
    real r1;
    real out0;                          // amounts paid by the last swap
    real out1;

    constructor(real x0, real x1) {
        require(x0 > 0 && x1 > 0);
        r0 = x0;
        r1 = x1;
        Tokens.move0(msg.sender, address(this), x0);
        Tokens.move1(msg.sender, address(this), x1);
    }

    // sells x tokens T0 for at least ymin tokens T1
    function swap0(real x, real ymin) public {
        require(x > 0);
        out1 = 0.997 * x * r1 / (r0 + 0.997 * x);
        require(out1 >= ymin);
        r0 += x;
        r1 -= out1;
        Tokens.move0(msg.sender, address(this), x);
        Tokens.move1(address(this), msg.sender, out1);
    }

    // sells x tokens T1 for at least ymin tokens T0
    function swap1(real x, real ymin) public {
        require(x > 0);
        out0 = 0.997 * x * r0 / (r1 + 0.997 * x);
        require(out0 >= ymin);
        r1 += x;
        r0 -= out0;
        Tokens.move1(msg.sender, address(this), x);
        Tokens.move0(address(this), msg.sender, out0);
    }
}

contract AMM2 {
    real r0;                            // reserves
    real r1;
    real out0;                          // amounts paid by the last swap
    real out1;

    constructor(real x0, real x1) {
        require(x0 > 0 && x1 > 0);
        r0 = x0;
        r1 = x1;
        Tokens.move0(msg.sender, address(this), x0);
        Tokens.move1(msg.sender, address(this), x1);
    }

    // sells x tokens T0 for at least ymin tokens T1
    function swap0(real x, real ymin) public {
        require(x > 0);
        out1 = 0.997 * x * r1 / (r0 + 0.997 * x);
        require(out1 >= ymin);
        r0 += x;
        r1 -= out1;
        Tokens.move0(msg.sender, address(this), x);
        Tokens.move1(address(this), msg.sender, out1);
    }

    // sells x tokens T1 for at least ymin tokens T0
    function swap1(real x, real ymin) public {
        require(x > 0);
        out0 = 0.997 * x * r0 / (r1 + 0.997 * x);
        require(out0 >= ymin);
        r1 += x;
        r0 -= out0;
        Tokens.move1(msg.sender, address(this), x);
        Tokens.move0(address(this), msg.sender, out0);
    }
}
