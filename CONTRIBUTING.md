# Contributing to pogo

pogo doesn't take pull requests or patches. The way to help is to
[open an issue](https://github.com/pogo-p/pogo/issues/new/choose): a bug, with the smallest P program that shows it, or a
feature you need. Report security problems [privately](SECURITY.md).

The rest of this page is for changing pogo in your own fork, and for its maintainers.

## Setup

The code and its unit tests are here. The functional tests are in [pogo-testcases](https://github.com/pogo-p/pogo-testcases):
programs with a known answer, and a runner that gives them to the `pogo` command. So are the benchmarks against other tools. Clone the two side by side, and install
[mise](https://mise.jdx.dev):

```sh
git clone https://github.com/pogo-p/pogo
git clone https://github.com/pogo-p/pogo-testcases
cd pogo
mise install          # Go, the linters and the other tools, at the versions pogo uses
mise run build        # fetches cvc5 and builds ./pogo with it bundled
```

If pogo-testcases is somewhere else, set `POGO_TESTCASES` to it.

## Checking a change

Every change to the code needs these three:

```sh
mise run test-quick        # the unit tests without the long proofs: about 3 minutes
mise run lint
mise run test-functional   # pogo-testcases with this checkout's pogo: about 4 minutes
```

Some need more:

| You changed | Also run | Look for |
|---|---|---|
| `pogo check` (`internal/p`) | `mise run bench` | slower, or more memory |
| `pogo verify` (`internal/p`, `internal/smt`) | `go test -short -timeout 40m ./internal/p`, about 10 minutes | failures |
| | `mise run test-functional` with a few folders of `tlaplus/specifications` | a case that is `not as known` |
| | `mise run compare-verify` | a proof lost, slower, or more memory |
| `pogo gen` (`internal/lifecycle`) | `mise run test-gen-random` | a program that hangs though its model is proven |
| Whether a program passes or fails | `mise run test-functional p` | a case that is `not as known`. A new difference from P gets [a page](docs/differences/README.md) |
| Speed or memory | [the benchmark for it](docs/run-benchmarks.md) | results that differ from the published ones |
| A dependency in `go.mod` | `mise run dev-licenses` | a changed `cmd/pogo/licenses.txt`: commit it |

Before a release, run all of them: `mise run test` is every unit test, with the race detector, in over half an hour, and
`mise run test-functional -- -long` every functional test, in about half an hour.

### Functional tests

Name a suite, a folder or a case to run only that, long ones too:

```sh
mise run test-functional gen/small/loops
mise run test-functional tlaplus/specifications/ewd998
```

[pogo-testcases' README](https://github.com/pogo-p/pogo-testcases#readme) has the suites, the other options and how to add a case.

What this version of pogo doesn't get right is listed here, in `testdata/known-failures.tsv`, with what pogo says and why. A
run fails when a case differs from that list, for better or worse. If the new answer is right, or a miss you can explain, add
`-- -update`, write the reason in the last column and commit the file.

## Rules

- **Never claim more than holds.** If pogo says "proved" for something false, that comes before any other work. When
  unsure, pogo must say it doesn't know.
- **A fix comes with a unit test** that fails without it. For the verifier, that's usually an entry in `langCases`
  (`internal/p/verify_lang_test.go`): a small program that proves, and a change that must break the proof. If users
  see the difference, add a test of the command in `cmd/pogo/main_test.go` too.
- **A new program with a known answer** goes to pogo-testcases.
- **pogo follows P.** Where it must differ, add a page to [docs/differences](docs/differences/README.md) with a small
  example and the reason.
- **Copies from other repositories stay as they are,** wrong ones too. A correction is another file that says why: P's tutorials
  are in `testdata/pogo/tutorial`, and corrected ones in `testdata/pogo/verify`, each change marked `// pogo:`.
- **Comments and docs** are short and say what is, not what changed.

## Where things are

| Path | What |
|---|---|
| `cmd/pogo` | the command line |
| `internal/p` | P: parser, type checker, interpreter, `check` and `verify` (experimental) |
| `internal/smt` | runs cvc5 |
| `internal/model` | loads a program, or the parts that `pogo gen` split a model into |
| `internal/memory` | how much memory a run may take |
| `internal/lsp` | `pogo lsp`: the protocol; what it says of a program is in `internal/p` (`analyze.go`, `lookup.go`, `complete.go`) |
| `internal/lifecycle` | `pogo gen`, `pogo explain` and the Go lint rules (experimental) |
| `docs` | how [check](docs/how-check-works.md) and [verify](docs/how-verify-works.md) work; every detail is in `docs/internals` |
| `testdata` | [the programs that the unit tests use](testdata/README.md) |

To see where time goes, set `POGO_CPUPROFILE=cpu.out` on any pogo command and open the file with `go tool pprof`.
