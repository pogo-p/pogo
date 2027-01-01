# A run that ends in a hot state fails verify

P's verifier doesn't look at the `hot` states of a `spec`. `pogo verify` looks for a run that ends in one, in the small worlds that it
searches for counterexamples:

```p
event eAsk; event eDone;
machine Client { start state S { entry { announce eAsk; } } }
spec Served observes eAsk, eDone {
  start state Idle { on eAsk goto Waiting; }
  hot state Waiting { on eDone goto Idle; }
}
```

```text
COUNTEREXAMPLE served.p:3:6: spec Served ends in hot state Waiting after 1 step: nothing is left to do (1 machine)
```

**Why:** the run is real, and `pogo check` calls it a bug too (`ended in hot state`). A program whose every `invariant` is proved can fail
this way.

- A run ends when no machine has a step to take: what is left for each is deferred, or isn't what its `receive` waits for, or the machine
  halted.
- A proof holds for any number of machines, so a run may have no machine of some kind, and nobody to do the work. The hint then gives the
  `init-condition` that says there is always one, such as `init-condition exists (m: Server) :: m is Server;`.
- Finding no such run proves nothing, and verify warns of that: a larger world may have one, and a run that never ends isn't looked at.
  `pogo check -x` looks at both, for the machines of its `test`. A [`measure`](verify-measure.md) proves that there is none at all.
- A `scenario` may end anywhere.

**To stay compatible with P:** nothing to do. With `--set verify.explore=0` verify doesn't look at hot states, and warns.
