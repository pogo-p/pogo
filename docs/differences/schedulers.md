# Schedulers, coverage and code generation

P compiles programs to C# or Java. pogo doesn't compile them: it checks and verifies them. `pogo check` samples fair
random schedules, as P does by default, and can also try every schedule.

P's options are flags; pogo's are [`.pogo.yml` settings](../config.md), or `--set key=value` for one run.

| P | pogo | Notes |
|---|---|---|
| `--sch-pct N` | `check.pct: N` | Unfair: the hot-state threshold isn't checked |
| `--sch-fairpct N` | `check.fair-pct: N` | PCT, then random, so liveness is checked |
| `--sch-probabilistic N` | `check.probabilistic: N` | Long runs of one machine; fair |
| `--sch-pos` | `check.pos: true` | Partial-order sampling; unfair |
| none | `--exhaustive` | Every schedule up to `check.max-steps`, with state caching |
| `--fail-on-maxsteps` | `check.fail-on-maxsteps` | With `--exhaustive`, the bug is a schedule that can run forever |
| `--timeout` | `check.timeout` | Per test |
| activity coverage | `--coverage` | Counts schedules, not events |

A bug replays from its seed: `--seed S` with the same setting. That includes PCT, at any worker count.

`--coverage` reports the states, handlers and receive cases reached; 0 means no schedule exercised it. A handler that
only reordered messages can reach shows as never reached: `check` keeps each sender's messages to a receiver in order,
as P does, while the proof doesn't.

Left out on purpose:

| P option | In pogo |
|---|---|
| `--sch-feedback`, `--sch-feedbackpct`, `--sch-feedbackpos`, `--sch-rl` | Nothing: each schedule would depend on earlier ones, so no parallel runs or replay by seed |
| `--replay x.schedule` | Replay with `--seed S` and the run's settings |
| `--graph`, `--graph-bug`, `--xml-trace` | Text traces in `pogo-out/`, and `--format json` |
| `--explore` | The search stops at the lowest failing seed |
| `--memout` | Nothing: a Go process has no such limit to set |
| `--mode pex`, `--sch-pex` | `--exhaustive` |

[How the schedulers work](../internals/check.md#schedulers).
