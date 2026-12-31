# `on null` is a step of the proof

A state's `on null` runs when the machine has nothing else to take. P's verifier leaves these handlers out, so it proves this wrong rule:

```p
machine M { start state S { on null goto T; } state T { } }
invariant stays: forall (m: M) :: m is S;
```

In pogo, `M.S on null` is a step like any other: rules must still hold after it, and its assertions must hold too.

**The proof lets it run whenever the machine is idle**, even with a message in flight to it. P's runtime does so as well: a message
can come later than it seems. Say S sends to X, then to R, and X answers by sending to R. R may handle that answer and then take the
null event before S gets to its second send. In the proof a handler runs as one step, so S's message is in flight by then.

**What to do:** a rule that needs "nothing was left to take" has to say what the machine knows instead, such as a count of the messages
it took.
