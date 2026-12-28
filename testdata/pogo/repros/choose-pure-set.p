// A body-less pure set, nonempty by init condition: the solver's model may give it no members (its sizeof apart from
// them) or every int, and the explicit search reported choose failing on that value as a counterexample.
event eGo;
pure S(): set[int];
init-condition sizeof(S()) > 0;
machine M {
    var v: int;
    start state Start {
        entry {
            v = choose(S());
            goto Done;
        }
    }
    state Done {}
}
init-condition forall (m: M) :: m.v == 0;
Theorem T {
    invariant bogus: forall (m: M) :: m is Done ==> m.v == 12345;
}
Proof P {
    prove T;
}
