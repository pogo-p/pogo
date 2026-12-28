# Security

Report a vulnerability [privately on GitHub](https://github.com/pogo-p/pogo/security/advisories/new), not in a public
issue. Include the output of `pogo version`, the steps to reproduce it, and what an attacker gains.

Fixes go into the latest release only.

A wrong verdict (`pogo verify` proves something false, or `pogo check` misses a bug) isn't a vulnerability: open an
[issue](https://github.com/pogo-p/pogo/issues/new/choose).

Neither is a search that uses a lot of time or memory: set [limits](docs/config.md) before running programs you don't
trust. On Go code, `pogo gen`, `pogo explain` and `pogo lint` use the Go toolchain, which compiles its dependencies, cgo
included: run them only on code you would build.

The Go toolchain may also download modules, or the Go version the project's `go.mod` names. To forbid both, set
`GOTOOLCHAIN=local GOPROXY=off`: a module or version you don't already have is then an error.

To check that a download is genuine, see [Installing](docs/install.md).
