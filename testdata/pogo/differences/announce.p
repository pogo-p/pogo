// P's verifier crashes ("Not supported statement: ...AnnounceStmt") on `announce`, which P's checker runs. pogo
// verifies it. See docs/differences/verify-announce.md.
event eDone;

spec Watch observes eDone {
    var seen: int;
    start state Waiting { on eDone do { seen = seen + 1; } }
}

machine M {
    var n: int;
    start state S {
        entry { n = 1; announce eDone; }
    }
}

init-condition forall (m: M) :: m.n == 0;
invariant small: forall (m: M) :: m.n <= 1;

Proof P { prove small; }
