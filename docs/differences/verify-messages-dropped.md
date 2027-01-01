# A message taken without a handler is no longer in flight

A state that ignores an event still takes it, and a machine that is sent `halt` takes that. No code runs, but the message is gone. So this
rule is wrong, and pogo doesn't prove it:

```p
machine M { start state S { entry { send this, eX; } ignore eX; } }
invariant kept: forall (e: eX) :: sent e ==> inflight e;
```

P's verifier proves it: an ignored event stays in flight there, and `halt` is never taken.

**Why:** P's runtime drops the message, so the rule fails as soon as the machine gets to it.

**What to do:** say what the machine knows instead, or `defer` the event if it has to wait.

The failing check is named `M taking a message without a handler`. Only rules that use `inflight`, [`waiting`](verify-waiting.md) or
[`before`](verify-before.md), also through a `pure` function, are checked there, and `halt` only if some code of the program sends it.

The proof doesn't know that a machine stops once it takes `halt`. It lets it go on, which only allows more than P does. A message sent to
it later counts as in flight.
