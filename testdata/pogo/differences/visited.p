// P rejects ("could not find name 'visited'") a foreach invariant naming the loop's progress, which pogo adds.
// See docs/differences/verify-foreach-visited-old.md.
event eHi;
machine M {
    start state S {
        entry {
            var peers: set[M];
            var p: M;
            peers += (this);
            foreach (p in peers)
                invariant forall new (e: eHi) :: forall (q: M) :: e targets q ==> q in visited;
            {
                send p, eHi;
            }
        }
        ignore eHi;
    }
}

invariant sent_hi: forall (e: eHi) :: inflight e ==> sent e;

Proof P { prove sent_hi; }
