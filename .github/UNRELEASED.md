# Unreleased

What changed since the last release: one line for each change that a user can notice, the newest last. A release moves the lines into
[CHANGELOG.md](../CHANGELOG.md) and empties this page.

**Each line starts with the pogo command it changes**, several with commas between: "- `pogo lint`: ...". A change that is of no command,
such as an install script, has none.

## Features

- `pogo check`: takes about 5% less time, up to 15% where the program has many small sets and maps.
- `pogo check`: an exhaustive search of a program with pure functions that have no body starts sooner: listing their values takes about
  half the time.

## Bug fixes

- `pogo verify`: a variable of type `event` holds null or an event, never a message. An assert such as `ev == eA || ev == halt || ev == null`
  was refuted with a trace that no run has.
- `pogo verify`: the explicit search explores programs with an init condition that only limits an abstract type's values, such as
  `forall (x: T, y: T) :: x != null && y != null ==> x == y`, instead of stopping at `the solver gave up on an initial state`.

## Docs

## Chores
