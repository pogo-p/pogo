# Changelog

## Until 1.0

1.0 is the milestone from which pogo's frontend stays compatible: the P it accepts, its commands and flags, and the keys of
`.pogo.yml`. Until then we try to keep it as stable as possible, and list here what does change. Experimental features aren't
part of this.

## 0.3.1

**If you use `pogo verify`, update and run it again.** 0.3.0 can say "verified" of a program that is wrong: one with a spec that gets an event
which its state has no handler for, or one with a test whose `main` can't start with null. `pogo check` finds both in 0.3.0 too.

**`pogo check` names the tests of a `test param` in a shorter way**, and its trace files too. `-t` still takes the long names.

### Features

- `pogo check`: takes about 5% less time, up to 15% where the program has many small sets and maps.
- `pogo check`: an exhaustive search of a program with pure functions that have no body starts sooner: listing their values takes about
  half the time.
- `pogo verify`: `e before f` in a rule says that message `e` was sent before `f`, and `e before m` that it was sent before all that machine
  `m` sends from now on, by way of other machines too. A proof then knows that a machine takes what was sent first.
- `pogo verify`: `--fail-fast` (`verify.fail-fast`) stops at the first counterexample, and says how much wasn't checked.
- `pogo verify`: a run that ends with a spec in a `hot` state is a counterexample, such as `spec Served ends in hot state Waiting after 6
  steps: nothing is left to do`. A program whose invariants are all proved can now fail. Where no such run is found, the warning says how
  far verify looked.
- `pogo verify`: `measure name for Spec: (numbers) by (e: event) :: picks;` proves that a spec leaves its `hot` states, in every run with any
  number of machines: the numbers go down until it does. P's compiler doesn't know `measure`, so it goes in a file that only pogo reads.
- `pogo skill`: `pogo skill go` says how Go's mutexes, `sync.Cond`, channels, ctx and calls look in P. `pogo skill modeling` has test
  parameters and more of the syntax, `pogo skill verify` a program that both `check` and `verify` run.
- `pogo check`: prints the steps that led to the first bug, and where they leave each machine: its state, its variables and the events it
  hasn't taken yet. The trace file has them too.
- `pogo check`: a trace says what each `$` and `choose` gave, what `choose` took it from, and the line of each choice, send, announce and `new`.
- `pogo check`: its help says what it takes, what `-x` is for, how to limit it and what it exits with. `pogo help check` prints it, as does `pogo help` with any
  other command. `pogo --version` works.
- `pogo check`: random schedules without a bug end with a note that `-x` tries every one.
- `pogo check`, `pogo gen`: the folder that they make for traces, `pogo-out/`, has a `.gitignore`, so that git leaves it out.
- `pogo skill`: `pogo skill check` goes from a bug to its cause, its fix and the test that keeps it fixed.
- `pogo check`, `pogo verify`: the error for `null` beside a machine's own type, such as `if (c != null)` with `var c: Call;`, says to write
  `default(Call)`.
- `pogo verify`: an event that is only announced needs no rule that says so. Without one, each state of each machine failed with
  `M never receives eDone in S`.
- `pogo verify`, `pogo lint`: a rule that says `sent e` or `inflight e` of an event that is only announced gets a warning: no machine is sent
  it, so the rule holds whatever the program does.
- `pogo skill`: `pogo skill check` says how to see that a fix is complete: what a model that is too small leaves out, such as more rounds of
  a job, and a stress test of the real code. `pogo skill modeling` says where to start when nobody knows the cause.
- `pogo verify`: a trace says what a machine enters a state with, as in `Client(1) enters S with null`. In a proof a machine may start with any
  argument, whatever a `new` gives it, and nothing showed that.
- `pogo check`: names a test of a `test param` by the parameters that differ between its tests, as in `withFix___requests_3`, and its trace
  file too. `--list` and `--format json` have them all, and `-t` takes both names.
- `pogo check`: `--expect-bug` (`check.expect-bug`) names the tests that must find a bug, such as those of the code before its fix. They
  pass when they do, in one line, and fail when they don't.

### Bug fixes

- `pogo verify`: a variable of type `event` holds null or an event, never a message. An assert such as `ev == eA || ev == halt || ev == null`
  was refuted with a trace that no run has.
- `pogo verify`: the explicit search explores programs with an init condition that only limits an abstract type's values, such as
  `forall (x: T, y: T) :: x != null && y != null ==> x == y`, instead of stopping at `the solver gave up on an initial state`.
- `pogo verify`: a crash of the solver on one query no longer ends the run with `solver exited (signal: segmentation fault)` or
  `write |1: broken pipe`. The query is asked in another way, or reported as unknown with the crash.
- `pogo verify`: a value cast from `any` is one that a program can hold: an event is no message, and a seq's length isn't negative. True
  asserts about one weren't proved, and some were refuted with a trace that no run has.
- `pogo verify`: a trace to a broken invariant passes the asserts of its last step. It could stop at a failing assert, with the note
  `the last one fails before the invariant can`, where another run breaks the invariant or none does.
- `pogo verify`: a replayed counterexample takes the messages to a machine in the order that P delivers them, whoever sent them. One
  that didn't was shown, sometimes with the note `NOT IN P'S ORDER` (`Overtakes` in JSON); the search goes on for a run that breaks the
  rule instead.
- `pogo verify`: a rule can ask what state a spec is in, as in `Served is Waiting`. It failed with `the verifier can't handle the name Served here`.
- `pogo verify`: the search for a counterexample runs on rules that call a function inside a `forall` or `exists`. It gave up with
  `Parse Error: Symbol 'b.j.5' not declared as a variable`.
- `pogo verify`: a spec that sees an event which its state has no handler for fails the proof, as it fails in `pogo check`. Such a program
  was called verified. Add `ignore` for the event, or an invariant that it can't come there.
- `pogo verify`: an assert on a text that `format` gives, such as `format("{0}", 1) == "1"`, is no longer refuted with a `replayed` trace in
  which it gives another text. The explicit search goes on past `format` instead of stopping there.
- `pogo check`: a spec that names an event twice, as in `observes eA, eA`, sees it once, as in P. It saw it twice, which could fail a correct
  program.
- `pogo verify`: a test whose `main` takes an `int`, a tuple or the like as it starts fails the proof, as a test starts its `main` with null. Such a
  program was called verified, while `pogo check` fails.

### Docs

- Three examples of Go code with its model in P: an HTTP server, an event queue and a cache library, in
  [examples](examples/README.md#go-code-with-its-model-in-p).

## 0.3.0

**`pogo verify` is now marked experimental.** We still find bugs in it, so check your rules with `pogo check` too. It and its settings may
change in any release. The fixes below are to its searches, traces and crashes: we know of no program that 0.2.0 says "verified" of wrongly.

### Bug fixes

- `pogo verify`: more proofs about maps inside tuples, that ended as unknown.
- `pogo verify`: the search with the solver finds an assert that fails before an `assume` that doesn't hold in the same step.
- `pogo verify`: the search with the solver knows that a machine that halts is done: its traces are replayed, and it finds rules that a
  `halt` taken breaks.
- `pogo verify`: says "after 1 step", not "after 1 steps".
- `pogo verify`: ends once all is proved, on Ctrl-C and at `verify.explore-timeout` for a program with a loop that only `$` ends, such as
  `while ($) { }`.
- `pogo verify`: when several asserts of a step can fail, the search with the solver gives each a trace that passes those before it, not one
  marked `NOT REPLAYED`.
- `pogo verify`: the search with the solver finds an assert that fails before an endless loop in the same step, and confirms a trace through
  a loop where the interpreter runs it to the same states.
- `pogo verify`: a trace with an abstract type (`type T;`) shows its null as `null`, and is confirmed, also where a pure function without a body
  is given one of its values. The search with the solver handles a `seq` of such a type.
- `pogo verify`: the explicit search explores programs with abstract types, instead of stopping at `the solver failed on an initial state:
  Parse Error`.
- `pogo verify`: a search of several worlds at once no longer crashes now and then (`concurrent map writes`) with an abstract type.
- `pogo verify`: no longer crashes where the result of a function that returns nothing is used, such as `f() == null`: it is null.
- `pogo verify`: a trace shows null of type `event` as `null`, not as an event, and an event that a variable holds by its name.

## 0.2.0

**If you use `pogo verify`, update and run it again.** 0.1.0 and 0.1.1 could say "verified" of some programs that are wrong: the bug fixes
below name each case. A correct program may now need one more `invariant` or `assert`.

### Features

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

### Bug fixes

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

### Chores

- `pogo verify`: its proofs about several machines that send each other messages are tested on random programs.
- `pogo verify`: what its search and the solver say is compared on random rules.

## 0.1.1

### Features

- A VS Code extension, [P (pogo)](https://marketplace.visualstudio.com/items?itemName=pogo-p.pogo-lsp): errors while you type, go to
  definition, completion, colours, and buttons that check a test.

### Bug fixes

- Two number conversions that GitHub's code scanning warned about are gone. Nothing that pogo does changes.
- Completion in the editor offers the variable of a `forall` or an `exists` only where it can be used, not after its scope ends.
- `pogo gen` no longer proves that a program ends when an error can keep a loop from ever looking whether to stop, and the word to stop comes from
  `main`, or is in a map, a `sync.Map` or a `CompareAndSwap`.
- `pogo gen` reports a loop that asks a function the same question each round and may get the same answer for ever. It proved such a program before.
- `pogo gen` no longer takes a function given to one library for one that every library may call: fewer wrong "possible" verdicts, smaller models.
- `pogo gen` sees that a loop ends when it asks a function about something else each round, such as the next day: smaller models.
- `pogo gen` no longer says "possible" for a loop that only reads its own copy of a struct, when another goroutine fills in a copy of its own.
- `pogo gen` with more than one worker looks at the other goroutines sooner when `main` may have a bug: more is done in the same time.

### Docs

- The README gives pogo's size as ~25 MB, not 28 MB.

## 0.1.0

First release: [P](https://p-org.github.io/P/) without .NET, Java or `.pproj`, in one Go binary with cvc5 bundled.

- `pogo check` runs your tests in many different orders and shows the steps to any bug. `-x` tries every order. A bug's seed
  runs it again.
- `pogo verify` proves your invariants for any number of machines. When it can't, it looks for steps that break the rule, and
  `--probe` suggests the missing fact.
- `pogo lint` warns about mistakes that P compiles, such as an event nobody handles.
- `pogo lsp` is a language server: errors and warnings while you type, proofs included, definitions, completion and an outline, in
  [any editor](docs/learn-p.md#in-your-editor) that has a client.
- Settings go in `.pogo.yml`; flags win over it.
- Experimental, and may change in any release: `pogo explain`, `pogo gen` and the Go `pogo lint` rules
  ([docs/lifecycle.md](docs/lifecycle.md)).
- Binaries for Linux, macOS and Windows (amd64, arm64), and an image `ghcr.io/pogo-p/pogo` for linux/amd64 and
  linux/arm64, signed keylessly with build provenance.
