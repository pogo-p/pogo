# pogo or P's own tools?

pogo runs the same language as [P's own tools](https://p-org.github.io/P/), so this isn't a choice for good: the same `.p` files
work in both, and you can switch back.

- **Choose pogo** to check and prove designs. It's one file to install, it's faster, and it shows more when a proof fails.
- **Stay with P** when you need something around the language: generated code, foreign functions in C# or Java, or PObserve.

## Side by side

| | pogo | P |
|---|---|---|
| **To install** | one file, solver included | .NET and Java; for proofs also UCLID5 and Z3 |
| **Project file** | none needed | `.pproj` |
| **Try many orders** | `pogo check` | `p check` |
| **Try every order** | `pogo check -x` | `p check --mode pex` |
| **Prove for any number of machines** | `pogo verify` (experimental) | `p compile` with target PVerifier |
| **When a proof fails** | the steps that break the rule, or a state the proof can't rule out; `--probe` suggests a missing fact | the rule that failed |
| **Foreign functions** | [not run](differences/foreign-functions.md): give them a body in P | C# and Java |
| **Generated code** | none | C# and Java |
| **Check a real system's logs** | no | PObserve |
| **Schedulers that learn from earlier runs** | [no](differences/schedulers.md) | feedback and reinforcement learning |

## Speed

On P's own tutorials, with 8 workers or solvers each:

- `pogo check` is 9.4 to 790 times faster, and 1.6 to 140 times with one worker. Programs whose runs are very long, such as
  4_FailureDetector, gain the least.
- `pogo verify` is 2.8 to 30 times faster on the proofs that both tools finish. A proof that fails can take pogo longer than P, as
  it also looks for a counterexample.

[Every tutorial, with times and memory](benchmarks.md).

## Proofs you can rely on

P reports nine of its ten proof tutorials as verified. Five of those nine have flaws that pogo reports:

- One has real bugs: its spec reads a key that may be missing, and its coordinator sends two messages in the wrong order.
- In the others the proof has a gap, such as a message that may be sent to nobody, or a rule that is already false at the start.

[What is wrong with each](differences/tutorial-verdicts.md). So a proof that passes in P may fail in pogo. It needs a missing fact
then, or the design has a bug: the counterexample tells you which.

## When to stay with P

| You need | Why pogo doesn't fit | A way around |
|---|---|---|
| Foreign functions in C# or Java | pogo has no .NET or Java inside | [Write them in P](differences/foreign-functions.md). `pogo verify` needs only their `requires` and `ensures` |
| The C# or Java code that P generates | pogo checks programs, it doesn't compile them | Keep P for that step, and check with pogo |
| [PObserve](https://p-org.github.io/P/advanced/pobserve/pobserve/): a real system's logs against a P spec | pogo only looks at the design | Keep P for that step |
| Feedback or reinforcement-learning schedulers | each run would depend on earlier ones, so a seed couldn't replay it | `check -x`, or [another scheduler](differences/schedulers.md) |

## Using both

A program that runs in P runs in pogo, unless it needs one of the things above. To keep a program that also runs in P:

- Leave out [what only pogo accepts](differences/README.md#works-in-pogo-not-in-p), such as `started`.
- Keep the `.pproj` file: pogo doesn't need it, and P does.
- Keep proofs in files of their own. P's checker doesn't load files with `invariant` or `Proof` in them.

## Coming from P

Run `pogo check` in your project's directory. If its `.pproj` includes other projects, pass their directories too:
`pogo check . ../Common/Timer`.

| P | pogo |
|---|---|
| `p compile` | not needed: `check` and `verify` load the `.p` files |
| `.pproj` | not needed: pass a directory, or set `run.paths` in `.pogo.yml` |
| `p check -tc tcX` | `pogo check --tests tcX` |
| `p check --list-tests` | `pogo check --list` |
| `p check -s 10000 -ms 5000` | `check.schedules` and `check.max-steps` in `.pogo.yml`, or `--set check.schedules=10000` for one run |
| `p check --sch-pct 3` | `check.pct: 3` |
| `p check --replay <file>` | `pogo check --tests tcX --seed <the bug's seed>` |
| `p compile` with target PVerifier | `pogo verify` |
| foreign functions in C# | [functions with a body in P](differences/foreign-functions.md) |

pogo gives P's verdict on the Correct, DynamicError and StaticError programs of P's regression suite, but for three
[where it finds real bugs](differences/module-system-regressions.md). Every known difference, with its reason:
[Differences from P](differences/README.md).
