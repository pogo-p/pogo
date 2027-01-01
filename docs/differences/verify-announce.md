# `announce` in proofs

P's verifier crashes on a program that uses `announce`. pogo proves it: no machine receives the event, and each spec
that observes it runs its handler. So for an event that is only announced, `sent e` and `inflight e` are never true, and pogo warns of a
rule that says them: `forall (e: eDone) :: sent e ==> ...` would hold for any program. Keep what the rule needs in a variable of a spec.

```p
machine M {
    var n: int;
    start state S { entry { n = 1; announce eDone; } }
}
```

P says `Not supported statement: ...AnnounceStmt`. pogo verifies it ([full program](../../testdata/pogo/differences/announce.p)).
`check` works in both tools.

**Why:** P's verifier has no case for `announce`, though P's checker does.
