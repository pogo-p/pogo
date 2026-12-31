# Unreleased

What changed since the last release: one line for each change that a user can notice, the newest last. A release moves the lines into
[CHANGELOG.md](../CHANGELOG.md) and empties this page.

**Each line starts with the pogo command it changes**, several with commas between: "- `pogo lint`: ...". A change that is of no command,
such as an install script, has none.

## Features

## Bug fixes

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

## Docs

- `pogo verify`: is now marked experimental. We still find bugs in it, so check your rules with `pogo check` too. It and its settings may change
  in any release.

## Chores
