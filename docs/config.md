# .pogo.yml

pogo works without a config file. To change a default, put a `.pogo.yml` in your project's root:

```yaml
version: "1"
run:
  paths: [p]               # where your .p files are
  exclude: ["testdata/*"]
check:
  schedules: 10000         # per test (default 1000)
  timeout: 10m             # per test (default: none)
verify:
  timeout: 60s             # per proof step (default 30s)
```

For one run only, use `--set`:

```sh
pogo check --set check.schedules=100000
```

Flags and `--set` win over the file. A misspelt key is an error.

## All settings

Every key, with its default. Which one to change when: [tuning](tuning.md).

### General

| Key | Default | |
|---|---|---|
| `version` | "1" | the file format; always "1" |
| `run.paths` | the file's directory | `.p` files or directories |
| `run.exclude` | none | paths to skip, such as `["testdata/*"]` |
| `output.dir` | pogo-out | where traces go |
| `output.format` | text | or `json` (`--format`) |
| `lint.enable`, `lint.disable` | all, none | Go analyzers to run or skip, such as `[sleep]` |
| `lint.strict` | false | show the Go warnings that lint isn't sure about too (`--strict`, [what they are](lifecycle.md#lint-rules)) |
| `lifecycle` | auto | experimental, for Go programs: model startup and shutdown from `func main`: `auto`, `on` or `off` |
| `gen.memory` | half of what's free | experimental: MB `pogo gen`'s search may hold before it stops ([when it doesn't finish](lifecycle.md#when-the-search-doesnt-finish)); 0: no limit |
| `gen.follow` | none | experimental: modules whose code `pogo gen` reads too (`--follow`), such as `[github.com/scmhub/ibapi]` ([look into a library](lifecycle.md#look-into-a-library)) |

### check

| Key | Default | |
|---|---|---|
| `schedules` | 1000 | random schedules per test |
| `seed` | 0 | the first schedule's seed (`--seed`) |
| `max-steps` | 10000 | where a schedule is cut; random ones get 10 times this |
| `fail-on-maxsteps` | false | report a schedule still running at the cut as a bug |
| `timeout` | none | per test |
| `workers` | 3/4 of the CPUs | |
| `exhaustive` | false | try every schedule (`--exhaustive`) |
| `coverage` | false | list what was never reached (`--coverage`) |
| `expect-bug` | none | regexp: the tests that [must find a bug](check.md#tests-that-must-find-a-bug) (`--expect-bug`) |
| `pct`, `fair-pct`, `probabilistic` | 0 | other schedulers; set at most one, above 0 |
| `pos` | false | partial-order sampling, one more scheduler |
| `tests.enable`, `tests.disable` | all, none | test names, such as `["tc*"]` |
| `tests.settings` | none | `schedules` and `max-steps` per test: `tcBig: {schedules: 100}` |
| `search-memory` | half of what's free | MB pogo may hold in an exhaustive search before it stops; 0: no limit |
| `worlds` | 100 | most sets of values tried for `pure` functions without a body; 0: all |
| `pure-ints` | 0 to machines - 1 | the ints those functions take and give, as `lo..hi` |

### verify

[`pogo verify`](verify.md) is experimental: these keys may change in any release.

| Key | Default | |
|---|---|---|
| `timeout` | 30s | per proof step |
| `workers` | 0 | solvers at once; 0: as many as `check.workers` |
| `proofs` | all | `Proof` blocks to check (`--proof`) |
| `probe` | false | name the facts an unproved step lacks (`--probe`) |
| `cores` | false | report premises a proof never used and steps that never run (`--cores`) |
| `fail-fast` | false | stop at the first counterexample; what wasn't checked by then has no verdict (`--fail-fast`) |
| `strategy` | race | `race`: prove and look for counterexamples together; `proof`: only prove; `proof-first`: prove, then look; `search`: only look |
| `deterministic` | false | limit the proof by work instead of time, for the same result on any machine |
| `solver-memory` | half of what's free | MB for all solvers together |

These tune loops in handlers and the search for counterexamples. You seldom need them:

| Key | Default | |
|---|---|---|
| `unroll` | 8 | loop rounds followed exactly |
| `unroll-budget` | 256 | MB of queries per step before loops are followed for fewer rounds; 0: no limit |
| `keep-timeout` | 2s | per check of what a loop keeps true; 0: `timeout` |
| `split-cases` | 8 | most cases a proof step is split into; below 2: none |
| `depth`, `machines`, `messages` | 10, 3, 3 | largest counterexample looked for |
| `search-timeout` | 10s | per solver query of the search |
| `explore`, `explore-timeout` | 1000000, 2m | most states and time for each set of machines; 0 time: no limit |
| `initial` | 1024 | most starting states tried for each set of machines |
| `search-memory` | a quarter of what's free | MB pogo may hold, without the solvers, before the search stops; 0: no limit |

## Comparing runs

To compare runs fairly, give both the same file with `--config`, and set `workers` and the memory limits in it, as their
defaults depend on the machine. With `--format json`, two runs with equal settings have the same `settings` hash.

## Output for tools

`pogo check --format json` prints a line for each test. A field that is false, 0 or empty is left out, but for `test`,
`schedules`, `seconds` and `settings`.

| Field | |
|---|---|
| `test` | the test's name |
| `schedules` | schedules run |
| `bug` | `msg`, and for a random search `seed`, which runs the schedule again (`--seed`) |
| `bugExpected` | the test is one of `expect-bug`: it fails if there is no `bug` |
| `internalError` | the same for a failure of pogo itself; the program may be fine |
| `traceFile` | the full path of the bug's trace |
| `scheduler` | the random search's scheduler, if not the plain one |
| `exhaustive` | every schedule was asked for (`-x`); the next ones go with it |
| `proven` | no schedule has a bug |
| `skippedInvariants` | how many rules the program has that only `pogo verify` looks at |
| `states`, `complete`, `cut` | states seen; the search finished; schedules cut off at `max-steps` |
| `reduced` | the model leaves out steps that this test may need: no bug is no proof |
| `outOfMemory`, `growth` | the search stopped at `search-memory`; the machines that make it large |
| `timedOut` | it stopped at `timeout` |
| `unchecked` | it stopped before one schedule ended, so nothing was checked |
| `coverage` | for each `scenario`, how many schedules `satisfied` it |
| `activity`, `receives` | with `--coverage`: the states entered and the handlers run, by machine |
| `pures` | the values tried for pure functions without a body |
| `lint` | warnings about the program: `at`, `warning`, `hint` |
| `seconds` | time taken |
| `settings` | a hash of the settings, see [comparing runs](#comparing-runs) |

## Exit codes

| Code | |
|---|---|
| 0 | nothing found: no bug, or every rule proved |
| 1 | a bug, none in a test of `expect-bug`, a rule that isn't proved, a warning of `pogo lint` |
| 2 | wrong flags or settings, files that can't be read, or nothing to run |
| 3 | the P program has an error, or uses something the command doesn't support |
| 4 | pogo itself failed: [please report it](https://github.com/pogo-p/pogo/issues) |
| 130 | stopped by Ctrl-C |
