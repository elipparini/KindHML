// Partial instances (`numwit.partial_instances`, 2026-12-14): one existential of a block fixed
// to a term of the state, the others left to the solver. The first term of x is the guard
// term of sell (x <= r).
pragma balance real;

contract P {
    real r;
    real out;

    constructor(real x) {
        require(x > 0.0);
        r = x;
    }

    function sell(real x) public {
        require(x > 0.0 && x <= r);
        out = x / 2.0;
        r = r - x;
    }
}

// true: x := r empties the reserve, y := out
// @groundtruth: True
property Sell_all {
    forall a : address .
    (is_EOA(a) && P.r > 0.0) ->
    exists x : real . exists y : real .
    << a : P.sell(x) >> (P.r == 0.0 && P.out == y)
}

// false: the reserve never becomes negative
// @groundtruth: False
property Sell_more {
    forall a : address .
    (is_EOA(a) && P.r > 0.0) ->
    exists x : real . exists y : real .
    << a : P.sell(x) >> (P.r == y && y < 0.0)
}
