# Unreleased

What changed since the last release: one line for each change that a user can notice, the newest last. A release moves the lines into
[CHANGELOG.md](../CHANGELOG.md) and empties this page.

**Each line starts with the pogo command it changes**, several with commas between: "- `pogo lint`: ...". A change that is of no command,
such as an install script, has none.

## Features

- `pogo lint`: a comment `//pogo:ignore <rule> <why>`, behind a line of Go or above it, silences one rule there.
- `pogo lint`: Go warnings that it isn't sure about show only with `--strict` or `lint.strict`: a goroutine without a ctx that may end some
  other way, and a new ctx that has its own cancel or timeout.
- `pogo lint`: a Go warning shows the line of code it is about, why it matters and how to fix it.
- `pogo lint`, `pogo check`, `pogo verify`: warn of a P state that is never entered though a `goto` leads to it, such as two states that
  only go to each other.
- `pogo verify`: short proofs finish about a second sooner: checking that P's start satisfies the init conditions rarely runs out its time.

## Bug fixes

- `pogo lint`: no longer warns about `context.Background` and `signal.NotifyContext` in a function that only `main` uses, such as `run` in
  `err := run()`.
- `pogo lint`: no longer warns about `context.Background` for cleaning up: in a `defer`, or after `<-ctx.Done()`.
- `pogo lint`: no longer warns about a goroutine without a ctx in a test, or one that runs an `http.Server` with a `Shutdown` or `Close`.
- `pogo lint`: no longer warns about `context.Background` for an OpenTelemetry metric, a goroutine whose `sync.WaitGroup` the function
  waits for, or the receiver before the ctx in the type of a method expression such as `(*Client).Get`.

## Docs
