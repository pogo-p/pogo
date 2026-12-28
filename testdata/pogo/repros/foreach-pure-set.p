// verify's search: a foreach over a body-less pure set failed as a runtime error on a model value of it
pure s(): set[int];
init-condition sizeof(s()) > 0;

machine M {
    var m: map[int, int];
    start state Start {
        entry {
            var a: int;
            m = default(map[int, int]);
            foreach (a in s()) {
                m[a] = 1;
            }
            goto Done;
        }
    }
    state Done {}
}

// true, but needs the loop's invariant to prove: unknown, so the search runs
Theorem T {
    invariant ones: forall (x: M, a: int) :: !(x is Start) && a in x.m ==> x.m[a] == 1;
}
Proof P { prove T; }
