// P's verifier crashes ("Not supported expr (...SizeofExpr)") on `sizeof`, which P's checker runs. pogo verifies it.
// See docs/differences/verify-sizeof.md.
event eAdd;

machine M {
    var s: set[int];
    start state S {
        entry { send this, eAdd; }
        on eAdd do { s += (1); }
    }
}

init-condition forall (m: M) :: m.s == default(set[int]);
invariant only_one: forall (m: M, x: int) :: x in m.s ==> x == 1;
invariant at_most_one: forall (m: M) :: sizeof(m.s) <= 1;

Proof P { prove only_one; prove at_most_one using only_one; }
