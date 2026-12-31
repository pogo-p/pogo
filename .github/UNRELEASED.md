# Unreleased

What changed since the last release: one line for each change that a user can notice, the newest last. A release moves the lines into
[CHANGELOG.md](../CHANGELOG.md) and empties this page.

**Each line starts with the pogo command it changes**, several with commas between: "- `pogo lint`: ...". A change that is of no command,
such as an install script, has none.

## Features

- `pogo lint`: a comment `//pogo:ignore <rule> <why>`, behind a line of Go or above it, silences one rule there.
- `pogo lint`: shows Go warnings about code that is often right only with `--strict`, or `lint.strict` in the config.
- `pogo lint`: a Go warning shows the line of code it is about, why it matters and how to fix it.
- `pogo lint`, `pogo check`, `pogo verify`: warn of a P state that is never entered though a `goto` leads to it, such as two states that
  only go to each other.
- `pogo verify`: warns of a test that puts one machine in another's place, such as `{ Client, Broken -> Server }`: a proof says nothing of it.
- `pogo verify`: short proofs finish about a second sooner: checking that P's start satisfies the init conditions rarely runs out its time.
- `pogo verify`: the search for a counterexample goes on past a `receive`, and the traces through one are replayed instead of marked
  "NOT REPLAYED".
- `pogo verify`: `waiting m` in a rule says that machine `m` is in a `receive`, and `waiting m for eX` in one that takes `eX`. An unproved
  "M never receives eX in S" has a hint with the invariant to add, when a `receive` there takes `eX`. Traces say `waiting` of such a machine.
- `pogo verify`: a counterexample that takes a message before one that the same machine sent first says "NOT IN P'S ORDER":
  no run takes those steps.
- `pogo verify`: says when it leaves out a spec's `hot` state, which only `pogo check` looks at.
- `pogo verify`: the warning that no start satisfies an init condition, such as `!exists (m: M) :: m == m`, says that every machine is there
  from the start.
- `pogo verify`: each trace counts machines from 1, as `pogo check` does, and lists the messages of a step in the order they were sent.
- `pogo skill`: new. Prints instructions that teach an AI assistant one task: `pogo skill modeling`, `check`, `verify`, `lint` or `gen`.
  `pogo skill pogo` is the page to install as a skill.

## Bug fixes

- `pogo verify`: no longer proves wrong rules about a program with a loop or recursion that changes a variable by a call in a `while`'s
  condition, in the target of a `send` or in an `assume`, or by declaring the variable again in the loop.
- `pogo verify`: no longer proves wrong rules about a program where an invariant, a loop invariant or a quantifier calls a `fun` that
  asserts, assumes or changes a variable: it says to write it as a `pure` function. It says so too for a `fun` that loops or calls itself,
  often an internal error before.
- `pogo verify`: no longer says "verified" of a program that fails deeper in a recursion than `verify.unroll`, in a function, in a
  spec's entries that lead back to themselves or in the handler of an event it raises again. A correct function may now need an
  `assert` of what holds at every call: a hint says so.
- `pogo lint`: no longer warns about `context.Background` and `signal.NotifyContext` in a function that only `main` uses, such as `run` in
  `err := run()`.
- `pogo lint`: no longer warns about `context.Background` for cleaning up: in a `defer`, or after `<-ctx.Done()`.
- `pogo lint`: no longer warns about a goroutine without a ctx in a test, or one that runs an `http.Server` with a `Shutdown` or `Close`.
- `pogo lint`: no longer warns about `context.Background` for an OpenTelemetry metric, a goroutine whose `sync.WaitGroup` the function
  waits for, or the receiver before the ctx in the type of a method expression such as `(*Client).Get`.
- `pogo verify`: a trace to a step that fails, such as a send to null, says "the last one fails" instead of "the the fails".
- `pogo verify`: no longer says "model-checked" of some broken rules over all ints or events, such as `m.n < 2 || !(x == 7)`, where one side
  of an `||` or `==>` doesn't use the variable.
- `pogo verify`: the search no longer goes past an `assume` it can't evaluate, such as one over every int, to a trace that can't happen.
- `pogo verify`: the search no longer calls an `assume` that doesn't hold a counterexample: such a run is outside the model, as in the proof.
- `pogo verify`: rules about any `event`, such as `inflight e ==> e is eA`, get the right answer from the search too. In a proof, as in P, a
  `goto` on its way is an event; the search left it out, so it could call a broken rule "model-checked" or show a trace against a true one.
- `pogo verify`: no longer stops with an internal error at a call without a result where both the function and an argument wait, such as
  `store(ask());`.
- `pogo verify`: no longer proves wrong rules about a program where a variable of one machine's type holds another machine, as after `k = n`
  or `o as K`: that what goes in is such a machine has to be proved.
- `pogo verify`: a `K` or a tuple passed to a pure function that takes `any` no longer makes every check of the step unknown.
- `pogo verify`: checks what a `print` shows: a division by zero, an index out of range or a cast that fails there could be in a program
  called "verified".
- `pogo verify`: runs the `entry` of each spec's start state, as P does before any machine. It was left out, so a failing `assert` in it was
  not found, and rules about what it sets could be proved though wrong, or fail though right.
- `pogo verify`: no longer warns that "the proof covers no run from P's start" for an init condition on a variable that the handler of an
  event raised in the start entry sets.
- `pogo verify`: with `verify.explore=0`, no longer shows a trace that starts with a machine already waiting in a `receive`.
- `pogo verify`: no longer proves a wrong rule in the middle of a handler, such as `x = 1; assert forall (m: M) :: m.x == 0;`. An `assert`, an
  `assume` or a loop's `invariant` over machines or events read the state as it was before the handler, in a spec too; right ones weren't proved.
- `pogo verify`: no longer proves that a message is still `inflight` after a state ignored it or it halted the machine. The search
  takes a `halt` that is sent, too: it called such a rule "model-checked".
- `pogo verify`: an `axiom` about what changes, such as `forall (m: M) :: m is S`, gets an error that says so, not an internal one.
- `pogo verify --probe`: also probes the steps after a `receive`.
- `pogo check`: a test's param may be called `started` where its name comes last in the `assume`.
- `pogo verify`: checks a state's `on null` too, which the proof and the search left out: an assertion that fails there, or a rule that breaks
  after it, could be in a program called "verified".
- `pogo verify`: no longer stops with an internal error at `old(x)` in a rule about all machines or values, such as a loop's
  `invariant forall (m: M) :: m != this ==> m.x == old(m.x)`.
- `pogo check -x`: with `check.fail-on-maxsteps`, a run that is still going at `check.max-steps` is a bug with a trace, not an internal error.
- `pogo check`: says that it doesn't look at the program's `invariant`s, so that "proven" isn't taken to be about them.

## Docs

## Chores

- `pogo verify`: its proofs about several machines that send each other messages are tested on random programs.
- `pogo verify`: what its search and the solver say is compared on random rules.
