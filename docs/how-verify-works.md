# How pogo verify works

`pogo verify`, which is [experimental](verify.md), doesn't run your program. It turns each step the program can take into a
question, and asks a solver, [cvc5](https://cvc5.github.io), whether the step can break a rule. cvc5 is inside the pogo binary.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/how-verify-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/how-verify-light.svg" />
  <img src="assets/how-verify-dark.svg" width="900" alt="When pogo is built, the cvc5 release is downloaded, checked, compressed and embedded in the binary. When you run pogo verify, your program becomes questions, one set per step. cvc5 processes, unpacked from the binary, answer them, and pogo reports the verdict." />
</picture>

## The idea

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/how-proof-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/how-proof-light.svg" />
  <img src="assets/how-proof-dark.svg" width="900" alt="pogo verify asks two questions: is the rule true at the start, and can any step make it false? If it starts true and no step breaks it, it is true in every state of every run." />
</picture>

Checking every run is impossible: there are endless many. pogo proves two things instead:

1. The rules hold when the program starts.
2. If the rules hold before a step, they hold after it, whichever step it is.

Together they cover every run of any length, with any number of machines. This is a proof by induction.

## From P to a question

A **step** is one machine taking one event in one state. The [shop example](quick-start.md#1-write-a-program) has the rule
`charges <= 1` and this step:

```c
on eCharge do { charges = charges + 1; }
```

pogo follows the handler with unknowns instead of values, and writes the question in SMT-LIB, the language solvers read.
Simplified:

```lisp
(declare-const charges Int)
(assert (<= charges 1))                ; the rule holds before the step
(assert (not (<= (+ charges 1) 1)))    ; and doesn't hold after it
(check-sat)                            ; is that possible?
```

cvc5 answers `sat`: yes, with `charges = 1`. So a second `eCharge` breaks the rule. With the fix, only the first charge
counts:

```lisp
(assert (not (<= (ite (= charges 0) (+ charges 1) charges) 1)))
```

Now cvc5 answers `unsat`: no value of `charges` can break the rule in this step.

| cvc5 says | Means |
|---|---|
| `unsat` | the step can't break the rule: proved |
| `sat` | the step can break it, from some state. That state may be one the program never reaches |
| `unknown` | cvc5 gave up or ran out of time: not proved |

The program is verified only when every question comes back `unsat`. The real questions also cover the other machines,
the events in flight and everything P stops a run on, such as a send to null. `pogo verify --dump DIR` writes them all to
a folder.

pogo asks each question once, and a slow one in several ways at a time. The full list of what it does to be fast, with
what each saves: [What verify leaves out](internals/verify.md#what-verify-leaves-out).

## When something isn't proved

pogo also looks for a real run that breaks the rule, with up to 3 machines, in two ways:

- **Run it:** the same interpreter as `pogo check` tries every step from the starting states, shortest runs first.
- **Ask cvc5:** is there a run of up to 10 steps that breaks the rule?

What it finds is printed as a `COUNTEREXAMPLE`, step by step. If it finds none, the rule may still be true: the proof
often lacks a fact ([what to do](verify.md#when-an-invariant-is-unknown)).

## How cvc5 gets into the binary

You install one file, and it has the solver in it. This happens when pogo is built:

1. **Download.** `go generate ./internal/smt` fetches the cvc5 1.5.0 release for the target OS and CPU from cvc5's GitHub
   page.
2. **Check.** Its SHA-256 must match the one written in [fetch.go](../internal/smt/fetch.go). If not, the build stops.
3. **Compress.** On 64-bit Linux, cvc5 goes from 22 MB to 9 MB.
4. **Embed.** `go build` puts the compressed file and its hash into the pogo binary, with Go's `//go:embed`.

cvc5 itself isn't changed. `pogo version --licenses` prints its licences.

## How pogo runs cvc5

1. **Unpack.** The first `pogo verify` writes cvc5 to your cache folder, which only you can write to:
   `~/.cache/pogo/cvc5-<hash>/pogo-cvc5` on Linux. Later runs reuse it, after checking its hash again: a changed file is
   replaced.
2. **Start.** pogo starts cvc5 as a separate process for each question, several at once. A new one each time keeps an
   answer from depending on the questions before it.
3. **Talk.** Questions go to its stdin, answers come back on its stdout. Nothing goes over the network.
4. **Limit.** Each question has a time limit, and new processes wait while the running ones use too much memory
   ([settings](config.md)). A process that ignores its limit is stopped, and the answer counts as unknown.

Two exceptions:

- **The container image** has cvc5 at `/usr/local/bin/cvc5`, so nothing is unpacked.
- **A build without it**, such as `go install`, uses the `cvc5` on your PATH, or fails if there is none.

`pogo version` says which one it uses.

## Where the code is

| Step | Code |
|---|---|
| Fetch cvc5 for a build | `internal/smt/fetch.go` |
| Embed and unpack it | `internal/smt/binary.go` |
| Start it and talk to it | `internal/smt/solver.go`, memory limits in `budget.go` |
| Split the program into steps and questions | `internal/p/verify.go` |
| Follow a handler with unknowns | `internal/p/vexec.go` |
| Turn P's types into SMT-LIB | `internal/p/vsort.go` |
| Look for a counterexample | `internal/p/explicit.go` (runs it), `vsearch.go` (asks cvc5) |

More: [using it](verify.md), [every detail](internals/verify.md), [how check works](how-check-works.md).
