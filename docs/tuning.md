# Tuning

Start without any settings. Change one only when pogo's output, or a symptom below, points to it.

The defaults go a long way: of the 203 files in the
[TLA+ examples translated to P](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/README.md), two raise the time limit
for a proof step.

Settings go in [`.pogo.yml`](config.md), or `--set key=value` for one run.

## Where to start

**`pogo check`**

1. While you write: `pogo check`. It's quick.
2. When it passes: `pogo check -x`. If it says `proven`, that test is done.
3. If `-x` doesn't finish: random schedules, many more than the default 1,000.

**`pogo verify`** (experimental)

1. While you write the proof: `pogo verify --dev --probe`. Add the facts it names, if they are true.
2. When nothing is unknown: `pogo verify`. Only this verdict counts, as `--dev` cuts the time limits.

## When check gives you trouble

| What you see | Do this |
|---|---|
| It passes, but the bug may be rare | `-x`. If that doesn't finish, raise `check.schedules` |
| The bug needs one machine to be very slow | `check.pct: 3`, as a second run beside the normal one |
| `spent ... steps in hot states`, but it would get there with more time | raise `check.max-steps`. `ended in hot state` is different: nothing can move any more, so more steps don't help |
| A program that never ends takes long | lower `check.max-steps` to a few hundred |
| It takes all your CPUs | lower `check.workers` |

- **More schedules.** The shop in the [quick start](quick-start.md#2-check-it) loses one receipt in 5,000. 1,000 schedules miss
  that bug, 10,000 find it.
- **PCT** holds machines back for long stretches. On [starve.p](../testdata/pogo/check/starve/starve.p), 10,000 random schedules
  find nothing and `check.pct: 3` finds the bug in 3. It isn't fair to every machine, so keep the normal run for liveness, or use
  `check.fair-pct`.
- **Fewer steps.** 54 of the TLA+ examples set `max-steps` below 1,000, most to 200-600.

### When `-x` doesn't prove it

| It says | Do this |
|---|---|
| `stopped at the memory limit` | make the test smaller (below), then raise `check.search-memory` |
| `stopped before the search finished` | raise `check.timeout` or `check.schedules`, whichever you set |
| `schedules cut at check.max-steps` | raise `check.max-steps`. If something in the model grows forever, such as a counter or a log, no limit is enough: bound it |

A smaller test helps more than more memory, as every machine multiplies the states. Start with the machines pogo names under
`the states differ most`: use fewer of them, with fewer variables and smaller values.

For Go programs, `pogo gen` has [a limit of its own](lifecycle.md#when-the-search-doesnt-finish): `gen.memory`.

### Pure functions without a body

pogo tries many versions of such a function.

| What you see | Do this |
|---|---|
| The function works on ints your test doesn't cover | set `check.pure-ints`, such as `1..4`. Keep it small, unless the functions only give ints |
| `check.worlds cut some sets' listing short` | raise `check.worlds` (0: all), or say more about the function in an `init-condition` |

## When verify gives you trouble

An `unknown` is most often a missing fact, not a lack of time. Go through these in order:

1. Run `--dev --probe`, and add what it names.
2. Give each `prove` a short `using` list.
3. Do what the hint says, if there is one (next table).
4. Raise `verify.timeout` (default 30s). The two TLA+ examples that do use 120 s and 180 s.

| What you see | Do this |
|---|---|
| a hint that names `verify.split-cases` | raise it |
| an `after:` line that names `verify.keep-timeout` | give the loop its own `invariant`, or raise the setting |
| a hint that a function calls itself more than `verify.unroll` deep | begin the function with an `assert` of what holds at every call ([example](differences/verify-unsupported.md)) |
| a warning that names `verify.unroll-budget` | give the loop its own `invariant`, or raise the setting |
| `unknown`, and you think there is a bug | look further: raise `verify.machines` and `verify.depth` |
| `explicit search stopped: ...` | raise the setting it names, such as `verify.explore-timeout` or `verify.search-memory` |
| `note: ...(verify.solver-memory)` | solvers waited for memory: raise it, or lower `verify.workers` |
| a failing proof takes long | `verify.strategy: proof` skips the search for a counterexample |
| only one `Proof` block matters now | `--proof <name>` |
| CI and your laptop disagree | `verify.deterministic: true` |

**Looking further** gets expensive quickly, so raise `machines` by one at a time. Two examples that go past the defaults (3
machines, 10 steps):
[SPA_Attack.p](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/specifications/SDP_Verification/SPA_Attack.p) with 6
machines, and [ACP_NB_WRONG.p](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/specifications/acp/ACP_NB_WRONG.p)
with 4 machines and 15 steps.

## Settings to copy

For a project, with a random check that takes longer but finds more:

```yaml
version: "1"
run:
  paths: [p]
check:
  schedules: 10000
  timeout: 10m
  tests:
    settings:
      tcBig: {schedules: 2000}   # a slow test
```

For CI, so that proofs don't depend on how fast the machine is, nor the limits on its size:

```yaml
version: "1"
check:
  workers: 4
  search-memory: 4000   # MB
verify:
  deterministic: true
  workers: 4
  solver-memory: 4000   # MB
  search-memory: 2000   # MB
```

## Leave these alone

- **`verify.unroll`, `verify.messages`**: a loop `invariant` or a missing fact helps more.
- **`check.pos`, `check.probabilistic`**: for those who know these schedulers [from P](differences/schedulers.md).
