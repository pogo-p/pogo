// P's verifier crashes ("An item with the same key has already been added"): Proof blocks A and B both prove nonneg.
// pogo verifies both. See docs/differences/verify-duplicate-proof-goal.md.
event eTick;

machine M {
    var n: int;
    start state S {
        entry { send this, eTick; }
        on eTick do { n = n + 1; }
    }
}

init-condition forall (m: M) :: m.n == 0;
invariant nonneg: forall (m: M) :: m.n >= 0;

Proof A { prove nonneg; }
Proof B { prove nonneg; }
