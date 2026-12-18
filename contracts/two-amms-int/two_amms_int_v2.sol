// variant: a fee of 0.3% on the input of swaps in both AMMs, kept in the reserves (Uniswap v2;
// in integers, the input counts for 997/1000 of itself)
// version: integer amounts, as in Solidity (divisions round down)
// Two constant-product AMMs on the same pair of tokens: ../two-amms-real/two_amms_real.sol with
// integer amounts. A swap may pay nothing (moves of 0 tokens are allowed).

contract Tokens {
    mapping (address => int) t0;       // wallets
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

    // the AMMs move the tokens of their users
    function move0(address from, address to, int n) public {
        require(msg.sender == AMM1 || msg.sender == AMM2);
        require(n >= 0 && t0[from] >= n);
        t0[from] -= n;
        t0[to] += n;
    }

    function move1(address from, address to, int n) public {
        require(msg.sender == AMM1 || msg.sender == AMM2);
        require(n >= 0 && t1[from] >= n);
        t1[from] -= n;
        t1[to] += n;
    }
}

contract AMM1 {
    int r0;                            // reserves
    int r1;
    int out0;                          // amounts paid by the last swap
    int out1;

    constructor(int x0, int x1) {
        require(x0 > 0 && x1 > 0);
        r0 = x0;
        r1 = x1;
        Tokens.move0(msg.sender, address(this), x0);
        Tokens.move1(msg.sender, address(this), x1);
    }

    // sells x tokens T0 for at least ymin tokens T1
    function swap0(int x, int ymin) public {
        require(x > 0 && r0 > 0 && r1 > 0);
        out1 = 997 * x * r1 / (1000 * r0 + 997 * x);
        require(out1 >= ymin);
        r0 += x;
        r1 -= out1;
        Tokens.move0(msg.sender, address(this), x);
        Tokens.move1(address(this), msg.sender, out1);
    }

    // sells x tokens T1 for at least ymin tokens T0
    function swap1(int x, int ymin) public {
        require(x > 0 && r0 > 0 && r1 > 0);
        out0 = 997 * x * r0 / (1000 * r1 + 997 * x);
        require(out0 >= ymin);
        r1 += x;
        r0 -= out0;
        Tokens.move1(msg.sender, address(this), x);
        Tokens.move0(address(this), msg.sender, out0);
    }
}

contract AMM2 {
    int r0;                            // reserves
    int r1;
    int out0;                          // amounts paid by the last swap
    int out1;

    constructor(int x0, int x1) {
        require(x0 > 0 && x1 > 0);
        r0 = x0;
        r1 = x1;
        Tokens.move0(msg.sender, address(this), x0);
        Tokens.move1(msg.sender, address(this), x1);
    }

    // sells x tokens T0 for at least ymin tokens T1
    function swap0(int x, int ymin) public {
        require(x > 0 && r0 > 0 && r1 > 0);
        out1 = 997 * x * r1 / (1000 * r0 + 997 * x);
        require(out1 >= ymin);
        r0 += x;
        r1 -= out1;
        Tokens.move0(msg.sender, address(this), x);
        Tokens.move1(address(this), msg.sender, out1);
    }

    // sells x tokens T1 for at least ymin tokens T0
    function swap1(int x, int ymin) public {
        require(x > 0 && r0 > 0 && r1 > 0);
        out0 = 997 * x * r0 / (1000 * r1 + 997 * x);
        require(out0 >= ymin);
        r1 += x;
        r0 -= out0;
        Tokens.move1(msg.sender, address(this), x);
        Tokens.move0(address(this), msg.sender, out0);
    }
}
