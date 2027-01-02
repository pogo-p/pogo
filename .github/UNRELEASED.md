# Unreleased

What changed since the last release: one line for each change that a user can notice, the newest last. A release moves the lines into
[CHANGELOG.md](../CHANGELOG.md) and empties this page.

**Each line starts with the pogo command it changes**, several with commas between: "- `pogo lint`: ...". A change that is of no command,
such as an install script, has none.

## Features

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

## Bug fixes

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

## Docs

- Three examples of Go code with its model in P: an HTTP server, an event queue and a cache library, in
  [examples](../examples/README.md#go-code-with-its-model-in-p).

## Chores
