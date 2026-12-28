# Changelog

## Until 1.0

1.0 is the milestone from which pogo's frontend stays compatible: the P it accepts, its commands and flags, and the keys of
`.pogo.yml`. Until then we try to keep it as stable as possible, and list here what does change. Experimental features aren't
part of this.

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
