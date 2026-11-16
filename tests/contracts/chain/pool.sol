// Crafted (2026-10-25, chain witnesses): a small lending pool whose price anyone can set. The
// net worth of a user a increases by three calls of a: setPrice(q) with q low makes a healthy
// borrower b liquidatable, liquidate(b, v) seizes collateral worth 1.1 * v at the price q, and
// setPrice(p) restores the price. setPrice(higher) alone also increases it, but only if a
// holds collateral, which the premise does not require: no single call works in every state.
pragma balance real;

contract Pool {
    real p;                             // price of the collateral token T1
    mapping (address => real) w0;       // wallets of the loan token T0
    mapping (address => real) w1;       // wallets of T1
    mapping (address => real) c;        // collateral in T1
    mapping (address => real) debt;     // debts in T0
    real res;                           // reserves of T0
    real amt;                           // temporary

    constructor(real s0, real s1, real p0) {
        require(s0 > 0 && s1 > 0 && p0 > 0);
        p = p0;
        res = s0;
        w1[msg.sender] = s1;
    }

    function transfer0(address to, real n) public {
        require(n > 0 && w0[msg.sender] >= n);
        w0[msg.sender] -= n;
        w0[to] += n;
    }

    function transfer1(address to, real n) public {
        require(n > 0 && w1[msg.sender] >= n);
        w1[msg.sender] -= n;
        w1[to] += n;
    }

    function deposit(real v) public {
        require(v > 0 && w1[msg.sender] >= v);
        w1[msg.sender] -= v;
        c[msg.sender] += v;
    }

    function withdraw(real v) public {
        require(v > 0 && c[msg.sender] >= v);
        c[msg.sender] -= v;
        w1[msg.sender] += v;
        require(c[msg.sender] * p * 0.8 >= debt[msg.sender]);
    }

    function borrow(real v) public {
        require(v > 0 && res >= v);
        res -= v;
        debt[msg.sender] += v;
        w0[msg.sender] += v;
        require(c[msg.sender] * p * 0.8 >= debt[msg.sender]);
    }

    function repay(real v) public {
        require(v > 0 && w0[msg.sender] >= v && debt[msg.sender] >= v);
        w0[msg.sender] -= v;
        res += v;
        debt[msg.sender] -= v;
    }

    function liquidate(address b, real v) public {
        require(msg.sender != b && v > 0 && w0[msg.sender] >= v && debt[b] >= v);
        require(c[b] * p * 0.8 < debt[b]);
        amt = 1.1 * v / p;
        require(c[b] >= amt);
        w0[msg.sender] -= v;
        res += v;
        debt[b] -= v;
        c[b] -= amt;
        c[msg.sender] += amt;
    }

    function setPrice(real q) public {
        require(q > 0);
        p = q;
    }
}

// @groundtruth: True
property Attack_any {
    forall a : address . forall b : address .
    (is_EOA(a) && is_EOA(b) && a != b && w0[a] > 0
     && debt[b] > 0 && c[b] > 0 && c[b] * p * 0.8 >= debt[b]) ->
    exists f1 : method . exists args1 : calldataargs .
    exists f2 : method . exists args2 : calldataargs .
    exists f3 : method . exists args3 : calldataargs .
    << a : Pool.f1(args1) >> << a : Pool.f2(args2) >> << a : Pool.f3(args3) >>
        w0[a] + (w1[a] + c[a]) * p - debt[a] >
        old(old(old(w0[a] + (w1[a] + c[a]) * p - debt[a])))
}

// The premise contradicts the invariant c >= 0 of the collateral (true: it never holds; the
// check of the property weakened to premise -> false proves it).
// @groundtruth: True
property Attack_any_vacuous {
    forall a : address . forall b : address .
    (is_EOA(a) && is_EOA(b) && a != b && c[b] < 0 && debt[b] > 0) ->
    exists f1 : method . exists args1 : calldataargs .
    exists f2 : method . exists args2 : calldataargs .
    << a : Pool.f1(args1) >> << a : Pool.f2(args2) >>
        w0[a] > old(old(w0[a]))
}
