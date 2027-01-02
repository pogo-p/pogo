# A spec must handle what it observes

A spec that sees an event fails the run if its state has no handler for it, as a machine does. So a proof has to rule that out:

```p
event eSeen;
machine M {
  start state S {
    entry { send this, eSeen; }
    ignore eSeen;
  }
}
spec Sees observes eSeen {
  start state Idle { }    // no handler for eSeen
}
```

pogo says `Sees never receives eSeen in Idle`, with the run that breaks it. P's verifier verifies this program, though P's own checker finds
the bug (`received event ... that cannot be handled`).

**Why:** without this, pogo would prove a program that `pogo check` breaks.

**What to do:** add `ignore eSeen;` to the state if the event means nothing there. If it can't come there, add an invariant that says so.

`halt` needs no handler: a spec that observes it stops.
