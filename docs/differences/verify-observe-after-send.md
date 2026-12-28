# A spec observing after a send is an obligation

In P a send is a scheduling point: the receiver may run before the sender's handler ends. The verifier runs a handler
as one step, so it can prove a spec assert that a real run breaks. P's verifier has this gap. pogo fails it instead:
"a spec observes e after a send to another machine in the same step".

```p
send b(), eGo;    // B may take eGo and announce eSeen here
announce eDone;   // so a spec can't count on eDone coming first
```

**Why:** without this, pogo would prove asserts that `pogo check` breaks.

**What to do:** announce (or send the observed event) first. A send to `this` and `new` don't count. A loop or
recursion that sends counts as having sent.

One of P's tutorials has this bug: see [tutorial-verdicts](tutorial-verdicts.md).
