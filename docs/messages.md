# What pogo's messages mean

Find the words that pogo printed, and what to do next.

## A mistake in the program

```text
$ pogo check my.p
pogo: my.p:4:23: expected ",", found "eGo"
    4 |     entry { send this eGo; }
      |                       ^
```

`4:23` is the line and the column, and the `^` marks the place. The mistake is there or just before it: here a comma is missing
after `this`. `pogo lint` shows its warnings the same way.

| It says | It means | Next |
|---|---|---|
| `expected ..., found ...` | the code isn't P | compare it with [Learn P](learn-p.md) |
| `... is a P keyword, so it can't be a name` | P uses this word itself, such as `data` or `keys` | rename it |
| `type mismatch: got string, want int` | a value of another type is needed | change the value, or the type of the variable |
| `got null, want Call; for no machine, write default(Call)` | P takes `null` only for the type `machine`, not for a machine's own type | write what it says, in `==` and `!=` too |
| `warning: ...` | the program runs, but this is probably a mistake | do what the end of the line says |

## pogo check: no bug

| It says | It means | Next |
|---|---|---|
| `1000 schedules, no bug` | none in the 1,000 runs it tried. A rare one can be left | run `pogo check -x` |
| `proven: every schedule explored to its end` | this test has no bug, in any order | nothing. To cover any number of machines, use `pogo verify` |
| `proven within limits` | the same, but the model says itself that it leaves cases out | read which ones |
| `tested, not proven: stopped before the search finished` | the time or the schedules ran out | make the test smaller, or raise the limit |
| `tested, not proven: ... cut at check.max-steps` | some runs were stopped early | bound what grows for ever, such as a counter, or raise `check.max-steps` |

## pogo check: a bug

The steps that led to it follow the first bug, and are in the trace file for each.

| It says | It means | Often fixed by |
|---|---|---|
| `assertion failed: ...` | one of your rules is broken | changing the design, or the rule if it's wrong |
| `machine M(1) can't handle event eGo in state S` | an event arrived in a state that doesn't mention it | `on`, `defer` or `ignore` in that state |
| `send to a null machine` | the variable was never set | setting it before the send |
| `map has no key 1` | the program read a key that isn't there | asking `1 in m` first |
| `deadlock: M(1) is blocked in receive` | M waits for an event that nobody will send | finding who should have sent it |
| `ended in hot state` | [see below](#hot-state) | |
| `spent ... steps in hot states` | [see below](#hot-state) | |

### Hot state

A `hot` state in a `spec` means "something must still happen", for example that a client is waiting for the lock.

- **`ended in hot state`**: nothing can move any more, and it didn't happen. Somebody waits for ever.
- **`spent ... steps in hot states`**: it hasn't happened for very long. Either it never will, or the run is too short: then raise
  `check.max-steps`.

## pogo verify

It is [experimental](verify.md). It prints several blocks for one problem. Look for the first `COUNTEREXAMPLE`: its steps are a bug. If there is
none, read the first `NOT INDUCTIVE`. The `FAIL` and `unknown` lines above them are often the same problem.

| It says | It means | Next |
|---|---|---|
| `verified` | the rules hold, always, for any number of machines | nothing |
| `COUNTEREXAMPLE` | steps from the start that break the rule | fix the design, or the rule |
| `COUNTEREXAMPLE ... ends in hot state` | nothing can move any more, and what [must happen](#hot-state) didn't | find who should have moved. If a machine is missing in the run, add the `init-condition` of the hint |
| `no measure proves that spec ... leaves its hot states` | no bug, but nothing says yet that it always happens in the end | write a [`measure`](differences/verify-measure.md), or look further with `pogo check` |
| `NOT INDUCTIVE` | one step breaks the rule, from a state that may never happen | if it can't happen, [say why](invariants.md#give-the-proof-its-reasons) in a new invariant |
| `unknown` | the solver couldn't decide, most often as a fact is missing | `pogo verify --dev --probe`, which suggests one |
| `hint: proved when assuming ...` | this fact would complete the proof | add it, if it's true |
| `replayed`, `explored` | pogo ran those steps, and they are real | trust them |
| `NOT REPLAYED, the trace may be wrong` | pogo couldn't run the steps to confirm them, for example as one needs a value of a pure function that the solver didn't give | read them yourself, or look for the bug with `pogo check` |
| `premise ... is used but no proof proves it` | something relies on an invariant that isn't proved yet | fix that invariant first |
| `never receives eGranted in Free` | the proof can't rule out that this event arrives in this state | say who gets which event, as `toClient` does in the [lock's proof](../examples/p/lock/proof.p) |
| `Main can start with null, as a test starts it` | the test's `main` takes an `int`, a tuple or the like as it starts, and a test gives it nothing | give the test a `main` that takes nothing and makes this one with `new` |
| `the target isn't null` | the proof can't rule out a send to nobody | say that the variable is set. If it's the argument of a `new`, [send it in an event](differences/verify-unsupported.md) |

## Words

| Word | Means |
|---|---|
| schedule | one run of the program, with its own order of events and choices |
| seed | the number of a schedule. `--seed` runs it again |
| state | where every machine is, with its variables and inbox |
| invariant | a rule that is true in every state |
| obligation | one small fact that a proof needs |
| trace | the steps of one run |
| safety | nothing bad ever happens |
| liveness | something good happens in the end |

More: [checking](check.md), [proving](verify.md), [tuning](tuning.md).
