# Check in detail

Details behind [pogo check](../check.md). Start with [how it works](../how-check-works.md). You don't need them to use it.

Random schedules are fair and get 10x `check.max-steps`, with the liveness threshold at half, as P's checker.
Parameterised tests (`param`, `assume`, t-wise) expand lazily. A test stopped before one schedule ended (`check.timeout`,
`check.search-memory`) checked nothing: it reports `FAIL` and exits 1.

## The exhaustive search

`check --exhaustive` (`-x`) visits each state once. [What its verdicts mean](../check.md#when-it-finds-none), and
[what to do when it proves nothing](../tuning.md#when--x-doesnt-prove-it). A model can say itself that it leaves something out, as
those of `pogo gen` do. A scenario counts here if a schedule satisfied it:

| In the model | A search without a bug is |
|---|---|
| a scenario `Assumed` | `proven`, if what the model's header lists comes to an end |
| a scenario `SomeRounds` (loops followed for a few rounds, buffers that hold less) or `Guessed` (schedules left at a guess) | `proven within limits` |
| a scenario `PastLimits`: the model stopped following a schedule at a limit of its own | `tested, not proven` |
| `//pogo:reduced` on a line of its own: its machines leave out steps that only the specs in that file are known not to need | `tested, not proven` in a test with specs or machines of another file (JSON: `reduced`) |

So is one where `check.worlds` left out values of the [pure functions without a body](#pure-functions-without-a-body).

Under `the states differ most`, `Many (43, model.p:12)` is in about 43 situations (its state, variables and queue), each as common as the
next. That is estimated from random schedules, tried once the search has gone through 100,000 of its own; they also find easy bugs
that it would come to late. A machine that only keeps track of the others is left out with `//pogo:mirrors <its name>` on a line of
its own (JSON: `growth`).

A schedule may run past `check.max-steps` as long as the search keeps finding states off its path; a model that only
grows is cut there.

A liveness bug is a cycle of steps, through hot states, that a fair scheduler could repeat forever. As in P, a
spec that enters a cold state has cooled, even in the middle of a step that ends in a hot one, and a hot state counts
between steps and at a choice in one, not when a step passes through it without a choice. `$$` is a fair choice:
such a cycle takes both ways, counted for each machine at each `$$` in the code, whatever its variables are.
`choose(values, fair)`, which P doesn't have, picks any of `values`, and a cycle that passes there takes each of `fair`
that it can. So `choose(can, must)` may always pass over what is in `can` alone, never what is in `must`.

A step that goes round a loop of gotos with a choice in it is taken to leave it sometime, if some choice does. One that no
choice leaves is a bug (`infinite loop`).

## What the search leaves out

None of this changes a verdict. pogo's tests hold it to that: random programs are searched with and without the first seven,
and compared with a second search that shares no code with pogo's. The arguments are [proved in P](verify.md#proved-in-p) too. Where steps must be counted as P does, pogo searches
without the first seven: with `check.fail-on-maxsteps`, and again after a schedule went on past 10x `check.max-steps`.

| | What is left out | Why no bug is lost |
|---|---|---|
| Local steps first | The other machines' steps, in a state where one machine's step sends, creates, announces and halts nothing | That step only uses up its machine's own event, so it can come before or after theirs with the same result |
| Steps apart | The other machines' steps, in a state where one machine sends, creates or tells a spec something and no other can come between: [when](#steps-apart) | None of the others can tell that it was taken first, nor can it that they were |
| Fewer pauses | P's pause after a send or `new`, up to the next send, `new`, `announce` or the end of the step | The code between touches only its own machine, so no other machine can tell when it ran |
| Choices joined | The ways through a step that come alike to its next pause, or to a `goto` | What follows depends on the place in the code and the values still read there, not on the choices before |
| Coins joined | The ways to toss `$ && $`, `$ \|\| $` and the like: one choice of true or false is left | Both results can come, and nothing keeps the single coins. `$` and `$$` mixed aren't joined |
| Dead variables | The value of a variable or local no code reads before writing it again; of a halted machine, all but its state's name | States that differ only there go on alike |
| Symmetry | A state that is another one with machines of a kind swapped | No code can tell the two apart |
| Saved states | Running a schedule again from its start: a worker goes on from the last 64 states of its path, and from one in 64 before them | The saved state is the same as the one run again |
| Shared subtrees | Nothing: a worker without work takes some of the choices another has still to try | Each choice is tried by one of them |

Each visited state is kept as a 64-bit hash with the steps it took, 12 bytes. Two different states with the same hash would
count as one. In a search of 100 million states the chance that this happens at all is about 1 in 3,700, and the hash
differs from run to run.

### Steps apart

When a machine's step sends an event, creates a machine or tells a spec something, the other machines' steps are left out in
that state if all of this holds:

- no other machine can send to the receiver first: none that can still send anything holds its name, and none can get it from
  the receiver or from a pure function without a body;
- the receiver can't take a `null` event or send to itself first;
- no other machine can still send or announce an event that a spec or scenario which saw this step observes;
- the step creates no machine, or no other can still create one: machines are numbered in the order they are created;
- some way through the step leads to a state that is new, or that the search is done with: not all go round, so no machine is
  put off for ever.

What a machine can still do is read off its code, from the state it is in and all that states it can go to. So a protocol
gains most where machines talk in pairs or along a ring, and nothing in the phases where many send to one.

It is off in tests with a spec that has hot states, where a cycle counts only if it is fair to each machine. A step that
halts its machine, takes a `null` event or goes round a loop of `goto`s never counts.

Which machine to try first is guessed from what steps from the same place in its code, with the same values, did before:
first the local ones, then one that is apart. This helps every search, the ones with hot states too.

### Dead variables

pogo goes backward over the code of each state, from every handler, and finds the variables that some code may read before
it writes them. The others are dead there. Code includes what a `goto`, a `raise`, a `receive` or a call leads to. Where a
machine waits inside a handler, it is what runs from there on, in the functions it is in too, and locals count like variables. A
variable is read, too, where only a part of it is written (`m[k] = v`, `t.x = v`), unless nothing reads it later: a log that
is only added to is dead, as is a count that only counts itself. What an `assert` or `print` says isn't a read: the
trace of a bug has the values. It is one where working out the text can fail or runs a function.

A variable of a spec that an init condition or axiom reads is never dead. An assignment that can fail keeps what it reads
alive.

### Symmetry

Nothing is swapped when code may tell machines of a kind apart:

- it has a foreign function;
- it uses a machine's name in `format`, other than for the text of an `assert`, `assume` or `print`;
- it goes through a set or map of machines in order: `foreach`, `keys`, `values`, an index into a set. `x in keys(m)`,
  `sizeof(keys(m))`, `choose(keys(m))` and the same with `values` don't depend on the order, so they are fine.

If that order makes no difference to what your code does, say so in that file with `//pogo:unordered` on a line of its own.
It is taken at its word: a wrong one can hide a bug.

A [pure function without a body](#pure-functions-without-a-body) that takes or gives machines doesn't stop the swapping. Its
values are a part of the state and are swapped too, so two states count as one only where the function says the same of
both: with a `next(w: W): W` that makes a ring, the ring may be turned. In a program with such a function, nothing is
swapped if a machine can go round a loop of `goto`s without an event.

pogo doesn't work this out for a `foreach` that sends to each machine. There the order does matter: the first machine to get
its message can act before the second one's is sent. Trying every order instead would be right, but it doesn't pay: on two
protocols that broadcast like this it made one search 7 times smaller, and another 3 times larger.

### What each saves

States visited without one of them, to the end of the search with one worker (`>`: stopped after 40 s). The programs are
in [pogo-testcases](https://github.com/pogo-p/pogo-testcases)' `bench/search`, with 6 participants and 3 rounds (Commit), 4
clients and 3 rounds (Lock), 9 nodes (Ring), 3 replicas, 2 writes and a read (Register) and 3 nodes (Poll, its test
tcCorrectTally).

| Without | Commit | Lock | Ring | Register | Poll |
|---|---:|---:|---:|---:|---:|
| nothing | 6,610 | 67,635 | 30,622 | 33,363 | 202,135 |
| local steps first | 416,480 | 864,508 | 805,210 | 87,948 | 266,517 |
| steps apart | 16,600 | 67,635 | 89,103 | 33,848 | 206,829 |
| fewer pauses | 15,366 | 136,361 | 108,789 | 71,937 | 483,767 |
| dead variables | 7,178 | 262,967 | 30,622 | 39,136 | 202,435 |
| the first seven | > 17 million | > 20 million | > 13 million | 4,130,186 | 6,161,192 |
| saved states: time | 0.01 s → 0.06 s | 0.07 s → 0.34 s | 0.10 s → 0.71 s | 0.04 s → 0.23 s | 0.36 s → 1.5 s |

Steps apart save more the more machines there are: Commit with 9 participants takes 177,229 states, and 1,395,143 without.

The others matter in some programs only:

- **Symmetry**: Lock marked `//pogo:unordered` takes 3,835 states instead of 67,635. The five as they are gain nothing from it:
  most go through their machines in order, and Ring's nodes each have a number. A ring of 6 nodes that is given by a
  `pure next(w: Node): Node` instead takes 61,131 states instead of 420,453.
- **Choices joined**: 12 states in a row, each with a `$` before its `goto`, take 13 schedules instead of 4,096.
- **Coins joined**: a loop of four rounds with `$ && $ && $ || $` takes 16 schedules instead of 2,401.
- **Shared subtrees**: Lock with 5 clients (1.25 million states) takes 2.6 s with one worker, 0.84 s with four and 0.59 s
  with eight.

## Pure functions with a body

Code may call a pure function with a body (`pure userSpa(): tSpa = (port = 22, open = false);`), and check
evaluates it at its arguments as an expression of code, which is what verify assumes: there the body expands where
the call is, in the same state. So one declaration serves code and proofs, with no `fun` copy. Check can't evaluate a
body (or one it calls) holding a proof expression (a quantifier, `sent`, `inflight`, `targets`, `started`, `waiting`,
`before`, a state test, a variable read through a machine) or what may choose, wait or change state (a call to a `fun`, `new`,
`$`, `choose`): calling it stops the run with "pure function X only runs in pogo verify", naming where.

## Machine-kind tests

`x is K`, where K is a machine kind, runs in code (a spec telling apart events from two kinds of machine, a handler
branching on its sender's kind): false for null, for a machine of another kind and for a spec. A test of a state
(`m is Waiting`) or an event label stays in proofs: P code can't read another machine's state.

## Pure functions without a body

A pure function without a body (an axiom-defined `le`, `btw`, `right`) runs in check too: when the test's main ends
its start entry, the solver lists every table of its values over the machines main created that the init
conditions allow, up to renaming, and each schedule takes one (`--exhaustive` takes each). `check.worlds` caps the
tables (100 by default, 0 for all; a capped listing says so, and names the init condition keeping null out of a
pure's set when tables differ in that, as quantifiers over a machine kind skip null), `check.pure-ints` sets the ints they
range over. Init conditions no table satisfies
fail the test: the proof covers no such world. They may take and give sets of machines, as protocols configure their
members and quorums (`pure rms(): set[machine];`, `pure isQuorum(s: set[machine]): bool;`): a set argument takes every
subset of the machines main created, so worlds where a function takes one stop at 10 machines, and at 8 where an init
condition quantifies over two at once. Quorums left abstract have many tables (13 on 3 acceptors, 123 on 4); init
conditions that pin them down (the majorities, by `2 * sizeof(q) > sizeof(acceptors())`) leave one. In an init condition
or axiom, a `forall` over ints takes only the `check.pure-ints`: if the condition matters at an int outside them, check may
run a world the proof excludes and report a false bug, but never hides one; widen the range then. An `exists`, or a
`forall` negated or compared with `==`, takes every int, and the solver may not finish (`check.timeout` stops it). One
giving a `set[int]` gives subsets of the `check.pure-ints` only: a world whose set needs an int outside them isn't run, so
widen the range to cover them. The range may be as wide as you like, such as `0..65535` for constants that are ports
(`pure port(): int;`), but holds at most 64 ints where each is listed: a function takes an int or gives a `set[int]`, or
such a `forall` ranges over ints. Use smaller numbers there. A spec's start entry runs before main's, so it can't call these
functions: read them in a handler, or have main announce them.

## Schedulers

P's options and pogo's settings are listed in [schedulers](../differences/schedulers.md). Random schedules follow P's
checker. `--exhaustive` walks every interleaving depth first with a visited-state cache, which also finds liveness bugs
as fair hot cycles that random search misses (Liveness_1_WarmState).

PCT (`check.pct: N`): machines get random priorities, the highest-priority enabled one runs, and at N random steps the
one on top drops to the lowest. It finds bugs that need a machine starved for long or a few precise preemptions
(testdata/pogo/check/starve: random misses it in 10,000 schedules, PCT finds it in under 20). As in P, a schedule runs
`check.max-steps`, not 10x; a liveness bug still shows when a run ends in a hot state. P places the change points
within the longest schedule it has run so far, so a failing seed replays only in the same sequence of runs; pogo places
them within the longest of ten fixed random schedules.

Fair PCT runs PCT for the first `check.max-steps`, then random up to 10x. Probabilistic runs the machine that ran last
again unless N coin flips all come up tails. POS runs machines by random priority, one not about to send first, and
once a send runs, every machine about to send to the same receiver gets a new priority. As in P, its scheduling point
comes before a send (the others' after it, which allows the same orders).

The feedback-guided and Q-learning schedulers are left out because each schedule depends on the ones run before it:
feedback search keeps schedules whose order of events is new and mutates them, and Q-learning learns which machine to
run.

## Coverage

For each machine kind a test created, `--coverage` counts the schedules that entered each state and ran each handler
(`on e do`, `goto`, `ignore`, `on null`; a `defer` counts when it held an event back). The text report gives the totals
and names what no schedule reached; `--format json` has every count. Each receive case counts the schedules that took
it; those in global functions, which any kind may run, are listed apart (`receives` in JSON). P counts events received
and sent per state instead, and writes the report to a file.

Coverage can't tell a handler that only reordered messages reach from dead code without the proof, so a translation
that keeps one for the proof says so in a `// not reached: ... (only reordered messages reach it)` line.
