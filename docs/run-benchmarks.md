# Run the benchmarks yourself

Every number in the README comes from a script in
[pogo-testcases' `bench` folder](https://github.com/pogo-p/pogo-testcases/tree/main/bench), beside the programs it runs. It runs both
tools on the same machine, one at a time, and writes a row for each run, so you can check any of them.

## Set up

You need Linux with systemd, git and [mise](https://mise.jdx.dev). Clone the two repositories side by side, or set `POGO_TESTCASES`
to where pogo-testcases is. The commands run from pogo:

```sh
git clone https://github.com/pogo-p/pogo
git clone https://github.com/pogo-p/pogo-testcases
cd pogo
mise install     # Go and the other tools, at the versions pogo uses
mise run build   # fetches cvc5 and builds ./pogo
```

`mise tasks` lists the benchmarks; their names start with `bench-`.

## Which command checks which number

| The claim | Run | How long | Also needed |
|---|---|---|---|
| [pogo against P](benchmarks.md) | `mise run bench-p` | 40 minutes, and 15 more the first time, to build P | podman, or docker with `ENGINE=docker` |
| [Searches against TLC and tlx](benchmarks-tla.md#the-same-protocols) | `mise run bench-tla-same` | 30 minutes | 12 GB of free memory |
| [Proofs against TLAPS](benchmarks-tla.md#against-tlaps) | `mise run bench-tla -- -e 'pogo tlaps'` | 1 to 2 hours | 13 GB of free memory, [21 GB for `tcp`](#the-total-for-tlaps) |
| [How many states a model has](benchmarks-tla.md#search-space) | `mise run bench-tla-poll` | 20 minutes | 12 GB of free memory |
| [Proofs and searches against Veil](pogo-or-veil.md#speed) | `mise run bench-veil` | 13 minutes | [Veil, built](#veil) |

mise installs the TLA+ tools the first time that one of their benchmarks runs. P and its verifier are built in a container.

## The quick versions

These take from seconds to 15 minutes, once the tools are there. They show that the tools agree and roughly how fast each is; the small runs are too
short for exact times.

```sh
mise run bench-tla-same small                          # how many states does each tool need?
ONLY=Ring mise run bench-tla-same                      # one of the five protocols, at its full size
mise run bench-tla -- -e 'pogo tlaps' locks_auxiliary_vars   # name one or more folders of TLA+ examples
mise run bench-tla-poll 3                              # 3 nodes instead of 4
mise run bench-veil small                              # every proof once, and small searches
RUNS=1 mise run bench-p                                # one run of each instead of three: about 15 minutes
```

## Reading the results

| Benchmark | The rows of your run | Every run, ours too, in pogo-testcases |
|---|---|---|
| `bench-p` | `pogo-out/bench-p/results.tsv`, medians on the screen | `bench/p/results.tsv` |
| `bench-tla-same` | `pogo-out/tla-same/results.tsv` | `bench/search/same.tsv` |
| `bench-tla-poll` | `pogo-out/tla/results.tsv` | `bench/search/poll.tsv` |
| `bench-tla` | `pogo-out/bench-tla/<time>/results.tsv` | `bench/tla/results.tsv` |
| `bench-veil` | `pogo-out/veil/results.tsv`, medians on the screen | `bench/veil/results.tsv` |

`git -C ../pogo-testcases diff bench` shows the rows that your run added to ours.

### Which rows are kept

The columns up to `run` are a row's key: the program and its size, the tool, its version and settings, the machine, and which of the repeated
runs it is. A run replaces only the rows with its own key, so measuring a new version never removes an older one's numbers. A
run that is stopped leaves every row it didn't get to.

- **A run that the table has isn't measured again:** its row is copied to `pogo-out`. So after an update of one tool, only that tool runs.
  `AGAIN=yes` measures everything.
- **A program or spec that changes keeps its key**, but is measured again, and its rows of the same version are replaced. The older ones are
  in git's history.
- **pogo's version** is its release, or `v0.0.0-<time, UTC>-<commit>` between releases, of the last commit that changed the program: one that
  only changed the docs is the same pogo. Rows are sorted, so the newest version of a tool comes last. The pages here show the newest
  that was measured.
- **The machine** is a row of `bench/machines.tsv`. Another processor, amount of memory or distribution is another machine, so your rows
  never replace ours. A new kernel isn't.
- **Only in `pogo-out`:** a `small` run, one of a pogo with uncommitted changes, a run that failed, and any run with `RECORD=no`.

pogo's own Go benchmarks (`mise run bench`) aren't among these: they compare pogo with an earlier pogo.

### The total for TLAPS

It counts the examples whose TLAPS proofs all pass:

```sh
awk -F'\t' '$4 == "tlaps" { n[$1, $2]++; ok[$1, $2] += $11 == "success"; t[$1, $2] += $13 }
  $4 == "pogo" { p[$1, $2] = $13 }
  END { for (k in n) if (n[k] == ok[k]) { files++; tlaps += t[k]; pogo += p[k] }; print files " files: pogo " pogo " s, TLAPS " tlaps " s" }' \
  pogo-out/bench-tla/*/results.tsv
```

TLAPS runs out of memory on `tcp` at the 10 GB that a run may take, and that leaves 36 examples. Ours had 17.5 GB:

```sh
MEM=17500 TIMEOUT=3600 mise run bench-tla -- -e 'pogo tlaps' tcp
```

## What makes a comparison fair

- **The same question.** The searches check the same rule of the same protocol, at the same size and in the same steps. How many states a tool
  needs for that is its own affair, and the tables show it. The scripts fail if a search doesn't end, or if pogo needs more states
  than the spec has. The proofs prove the same rule, but each tool on its own model of the protocol.
- **The same resources.** 8 workers or solvers for each tool, and one run at a time. P and pogo both run in the same container.
- **Default settings**, but for the workers, memory and time a tool may use.
- **A quiet machine.** Other programs slow the tools down unevenly. Close them first.
- **Your machine isn't [ours](#the-machine).** Expect other seconds, and ratios that are close.

## The machine

Every published number is from one desktop:

| | |
|---|---|
| Processor | AMD Ryzen 9 9950X3D, 16 cores, 32 threads |
| Memory | 32 GB |
| System | Arch Linux, kernel 7.3.10 or 7.3.11 |
| pogo built with | Go 1.27.5 |
| TLC runs on | Java 25.0.5.1 (Temurin) |

Each row in pogo-testcases' `bench` names its machine and, in its settings, the Go, Java or Lean version.

## Veil

Veil needs [Lean](https://lean-lang.org/install/) and clang, 5 GB of disk and a while to build. Put it beside pogo:

```sh
git clone https://github.com/verse-lab/veil ../veil
git -C ../veil checkout d618dab   # the version we measured
(cd ../veil && lake build)
```

A checkout somewhere else: `VEIL=<path> mise run bench-veil`.

## A result that doesn't match?

Please [open an issue](https://github.com/pogo-p/pogo/issues) with the results file and your machine. A comparison that is unfair to the
other tool is a bug too.
