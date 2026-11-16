
contract Additivity {
    int v;

    constructor(int initial_v) {
        v = initial_v;
    }

    function add(int c) public {
        v = v + c;
    }
}
property P1_true {
    forall c1 : int .
    forall c2 : int .
    exists c3 : int .
    exists v12_storage : int .
    exists v3_storage : int .
    forall addr : address .
    is_EOA(addr) ->
    (<< addr : Additivity . add(c1) $ 0 >>		
       (<< addr : Additivity . add(c2) $ 0 >>		
            (v12_storage == v)))
    &&
    (<< addr : Additivity . add(c3) $ 0 >>		
            (v3_storage == v))
    &&
    (v12_storage == v3_storage)
}


property P2_false {
    forall c1 : int .
    forall c2 : int .
    forall c3 : int .
    exists v12_storage : int .
    exists v3_storage : int .
    forall addr : address .
    (<< addr : Additivity . add(c1) $ 0 >>		
       (<< addr : Additivity . add(c2) $ 0 >>		
            (v12_storage == v)))
    &&
    (<< addr : Additivity . add(c3) $ 0 >>		
            (v3_storage == v))
    &&
    (v12_storage == v3_storage)
}

/*
property P_signature_error {
    forall v1 : int .
    forall addr : address .
    (<< addr : Additivity . add() $ 0 >>		
            true)
}
*/



property P3_true {
    forall addr : address .
    is_EOA(addr) ->
    << addr : Additivity . add(2) $ 0 >>		
        v == old(v)+2
}


property P4_false {
    forall addr : address .
    << addr : Additivity . add(v) $ 0 >>		
        v == old(v)+3
}

property P5_true {
    forall addr : address .
    is_EOA(addr) ->
    << addr : Additivity . add(v) $ 0 >>		
        v == 2*old(v)
}

property P6_false {
    forall addr : address .
    << addr : Additivity . add(v) $ 0 >>		
        v == 3*old(v)
}


property P7_true {
    forall addr : address .
    is_EOA(addr) ->
    << addr : Additivity . add(1) $ 0 >>		
    << addr : Additivity . add(v) $ 0 >>		
        v == 2*(old(old(v))+1)
}


property P8_false {
    forall addr : address .
    << addr : Additivity . add(1) $ 0 >>		
    << addr : Additivity . add(v) $ 0 >>		
        v == 2*old(old(v)) +1
}


property P9_true {
    forall addr : address .
    is_EOA(addr) ->
    << addr : Additivity . add(v) $ 0 >>		
    << addr : Additivity . add(1) $ 0 >>		
        v == 2*old(old(v)) +1
}


property P10_false {
    forall addr : address .
    << addr : Additivity . add(v) $ 0 >>		
    << addr : Additivity . add(1) $ 0 >>		
        v == 2*(old(old(v))+1)
}
