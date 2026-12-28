// P's type checker rejects ("types event and ePing are incomparable") casting an event to its kind with `as`, which
// pogo accepts. See docs/differences/verify-event-cast.md.
event ePing: (from: M);
machine M {
    start state S {
        entry { send this, ePing, (from = this,); }
        ignore ePing;
    }
}

invariant from_m: forall (e: event) :: sent e ==> (e is ePing ==> (e as ePing).from is M);

Proof P { prove from_m; }
