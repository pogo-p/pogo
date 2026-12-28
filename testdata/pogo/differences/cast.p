// P's verifier crashes ("Not supported expr (...CastExpr)") on `as`, which P's checker runs. pogo verifies it.
// See docs/differences/verify-cast.md.
machine M {
    var n: int;
    start state S {
        entry { n = 1; }
    }
}

init-condition forall (m: M) :: m.n == 0;
invariant one_or_zero: forall (x: machine) :: x is M ==> (x as M).n <= 1;

Proof P { prove one_or_zero; }
