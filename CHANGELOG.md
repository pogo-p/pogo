# Changelog

## Until 1.0

1.0 is the milestone from which pogo's frontend stays compatible: the P it accepts, its commands and flags, and the keys of
`.pogo.yml`. Until then we try to keep it as stable as possible, and list here what does change. Experimental features aren't
part of this.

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
