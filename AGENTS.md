# pogo

pogo checks and proves P programs. [CONTRIBUTING.md](CONTRIBUTING.md) has the setup, which checks a change needs, the rules and where things
are. This page is what else an agent has to know.

- **Soundness first:** if verify claims more than holds, `check -x` proves what doesn't, or a trace is wrong, stop and fix that before any
  other work. Report a suspicion; never work around it.
- **After core work** (`internal/p`, `internal/smt`, `internal/model`, `internal/memory`, `cmd/pogo`): the tests and `mise run compare-verify`, then simplify the change, then
  commit.
- **Core fixes get two tests:** a unit test, such as a `langCases` entry in `internal/p/verify_lang_test.go`, and, where it fits, a test of
  the command through `run(...)` in `cmd/pogo/main_test.go`.
- **Memory rises are regressions:** a higher peak in `mise run compare-verify` is explained or fixed, even with the same verdicts. Prefer
  changes that shrink the memory per state.
- **Functional tests are in pogo-testcases**, unit tests here. `mise run test-functional gen/small/loops` or `-- -topic loops` runs the part
  that a change is about. A new program with a known answer goes there.
- **The TLA+ specs are a test bed:** pick a few folders that exercise the change, such as
  `mise run test-functional tlaplus/specifications/ewd998`. There is no need to run them all.
- **Copies from other repositories are true copies** (P's programs, the TLA+ specs, Veil's examples), wrong ones too. A correction is
  another file that says why: a corrected tutorial goes in `testdata/pogo/verify`, each change marked `// pogo:`. An experiment on an
  edited copy isn't P's result. Don't work around a gap in P's verifier: document it in `docs/differences` with the smallest program
  that shows it.
- **Every difference from P is explained** on a page in `docs/differences`, with the smallest program that shows it.
- **Never push, publish or open an issue on GitHub** without asking the maintainer first.
