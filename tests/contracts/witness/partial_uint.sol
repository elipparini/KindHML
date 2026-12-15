// Partial instances with a uint existential (`numwit.partial_instances`, 2026-12-14): the
// guard term k of add (x <= k) is an int, which may be negative, so it is no term for the
// uint d; the term n is, with the conjunct n >= 0 (the domain of d, as in `numwit.instances`).

contract U {
    int k;
    uint n;

    constructor() {
    }

    function setk(int x) public {
        k = x;
    }

    function add(int x) public {
        require(x <= k);
        n = n + 1;
    }
}

// false: setk(-1) leaves no natural d with d <= k
// @groundtruth: False
property Add_some {
    forall a : address .
    is_EOA(a) ->
    exists d : uint . exists e : int .
    << a : U.add(d) >> (U.n == old(U.n) + 1 && e == d)
}
