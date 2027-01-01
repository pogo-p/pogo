<div align="center">

<br />

<img src="docs/assets/logo.png" width="150" alt="pogo" />

# pogo

**Find the concurrency bugs in your code that tests miss, or prove that your rules always hold.**

**[Quick start](#quick-start)** &nbsp;·&nbsp; **[Why pogo?](#why-pogo)** &nbsp;·&nbsp; **[Benchmarks](#benchmarks)** &nbsp;·&nbsp; **[Coming from P](docs/pogo-or-p.md#coming-from-p)** &nbsp;·&nbsp; **[Docs](#docs)**

<br />

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/check-vs-verify-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/check-vs-verify-light.svg" />
  <img src="docs/assets/check-vs-verify-dark.svg" width="900" alt="pogo check tries some of a program's possible runs: 1,000 miss a rare bug, up to 10,000 find it. pogo verify covers every possible run: it finds the bug, and proves the fixed program." />
</picture>

</div>

<br />

pogo finds concurrency bugs: the ones that need things to happen in just the wrong order, which ordinary tests rarely hit. It
shows you the steps that lead to the bug, and can prove that the fix leaves none.

You give it a model of your code, made of **machines**. A machine is much like a goroutine with a channel of its own: it takes one
message at a time, and shares no memory with the others. Your goroutines, workers or services each become one. The model is written in
[P](https://p-org.github.io/P/), a small language that takes [10 minutes to learn](docs/learn-p.md), and two commands check it:

| | `pogo check` | `pogo verify` (experimental) |
|---|---|---|
| **What it does** | runs your tests, with messages in many different orders | proves your rules, without running anything |
| **You write** | a test: which machines to run | invariants: what must always be true |
| **If it finds a bug** | the steps that led to it | the steps that break the rule |
| **If it passes** | no bug in the orders it tried, or in any with `-x` | the rules hold, for any number of machines |

## Quick start

Install it on Linux or macOS:

```sh
curl -fsSL https://raw.githubusercontent.com/pogo-p/pogo/main/install.sh | sh
```

or on Windows, in PowerShell:

```powershell
irm https://raw.githubusercontent.com/pogo-p/pogo/main/install.ps1 | iex
```

There are [other ways](docs/install.md), Docker among them.

Then try it on [shop.p](examples/p/shop/shop.p). A shop charges a customer's card. Once in 5,000 times the receipt gets lost, so the
shop tries again, and the customer pays twice:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/how-p-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/how-p-light.svg" />
  <img src="docs/assets/how-p-dark.svg" width="900" alt="A shop sends a bank an event, which waits in the bank's inbox. The bank takes it and charges the customer once. The receipt gets lost, the shop sends the event again, and the bank charges twice: a bug." />
</picture>

1,000 random runs miss a bug this rare. `-x` tries every possible run, and finds it:

```text
$ pogo check shop.p
ok   oneOrder: 1000 schedules, no bug (1ms)
note: random schedules can miss a bug: pogo check -x tries every one

$ pogo check -x shop.p
BUG  oneOrder: shop.p:8:7: assertion failed: customer charged twice
     exhaustive search after 1 schedules, 6 states (0s); trace: pogo-out/trace-oneOrder.txt
       Shop(1) enters Paying
       Shop(1) creates Bank(2) at shop.p:17
       Bank(2) enters Open
       Shop(1) sends eCharge to Bank(2) at shop.p:18
       Shop(1) chooses 0 at shop.p:20
       Bank(2) dequeues eCharge in Open
       Shop(1) sends eCharge to Bank(2) at shop.p:20
       Bank(2) dequeues eCharge in Open
     at the end:
       Shop(1) in Paying
       Bank(2) in Open, charges = 2
```

**[The quick start](docs/quick-start.md)** goes on from here: it explains the program, fixes the bug and proves the fix.

## Where it fits in your work

Write your code as you always do. Then ask your AI assistant to model it in P and look for concurrency bugs with pogo:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/workflow-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/workflow-light.svg" />
  <img src="docs/assets/workflow-dark.svg" width="900" alt="You write code that books a seat. Your assistant models it in P. pogo finds an order of events in which two users get the same seat. Your assistant explains it, you fix the code, the model follows, and pogo finds no order that breaks the rule." />
</picture>

pogo checks the model, not your code, so a step that the model leaves out can hide a bug.
[Working with pogo](docs/workflow.md) goes through this example and shows what to look for in a model. The
[pogo skill](docs/quick-start.md#let-an-ai-assistant-do-it) teaches your assistant how to do it. No code yet?
Describe the design to it instead.

## Why pogo?

Each of these four tools can try random orders, try every order for a fixed size, and prove a rule for any size. They differ in:

| | **pogo** | [P](docs/pogo-or-p.md) | [TLA+](docs/pogo-or-tla.md) | [Veil](docs/pogo-or-veil.md) (Lean) |
|---|---|---|---|---|
| **You write** | machines that send messages, in P | the same | formulas for each step | steps and relations, in Lean |
| **For a proof, you write** | the facts that always hold (invariants) | the same | the invariants, and the steps between them | the invariants, and Lean where automation stops |
| **A failed proof shows** | **the steps that break the rule**, or the fact that is missing | which rule failed | which step failed | a state from which one step breaks it |
| **To install** | **one file**, ~25 MB | .NET and Java; UCLID5 and Z3 for proofs | Java for TLC; TLAPS for proofs | Lean, clang and a build: 5 GB |

pogo is also faster than the others on most of what we [measured](#benchmarks), though not on all of it: tlx, one of TLA+'s tools, won our
largest search, and small proofs are quicker in TLAPS.

pogo replaces P's own tools: the language is the same, so P programs work as they are. See the
[differences from P](docs/differences/README.md).

## Benchmarks

<div align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-light.svg" />
  <img src="docs/assets/bench-dark.svg" width="100%" alt="On P's tutorials, pogo checks 9.4 to 790 times faster than P and proves 2.8 to 30 times faster. On five protocols, pogo searches 7.6 to 200 times faster than TLC. It is 2.6 to 72 times faster than tlx on four, and 2.2 times slower on the largest. pogo proves 37 of TLA+'s examples in 176 seconds where TLAPS takes 1,051, but TLAPS is 6 times faster on EWD840." />
</picture>

<sub>&#42; P's own proof has a mistake, so both tools ran <a href="docs/differences/tutorial-verdicts.md">a copy with it fixed</a>.</sub>
</div>

<br />

What the others take, beside pogo. 2x is twice as much, so smaller is better:

| | **pogo** | P | TLA+ | Veil |
|---|---|---|---|---|
| **Time to `check`** | **1x** | 9.4x to 790x | TLC 7.6x to 200x<br />tlx 0.5x to 72x | 13x to 360x, and 6 to 8 s to build a checker |
| **Time to `verify`** | **1x** | 2.8x to 30x | TLAPS 6.0x in total | 1.4x to 17x |
| **Memory to `check`** | **1x**, from 30 MB | 4.8x to 8.4x | TLC 0.5x to 61x<br />tlx 0.7x to 120x | 1.7x to 61x |
| **Memory to `verify`** | **1x**, mostly 100 to 400 MB, 2 GB at most | 4.8x to 15x | TLAPS 0.06x to 33x, 0.5x at the median | 1.5x to 4.2x |

The largest differences are where pogo can leave out the most orders of events, because they can't matter.

- **Against P:** [every tutorial, with times and memory](docs/benchmarks.md).
- **Against TLA+:** [speed and search space](docs/benchmarks-tla.md). For the searches, the TLA+ specs take the same steps as the P programs.
  The usual TLA+ spec takes larger steps, which is quicker and can miss bugs.
- **Against Veil:** [five proofs and three searches](docs/pogo-or-veil.md#speed).
- **Run them yourself:** [one command for each comparison, and a quick version of each](docs/run-benchmarks.md).

## Docs

| | |
|---|---|
| **Start here** | [Quick start](docs/quick-start.md) · [Learn P](docs/learn-p.md) · [Working with pogo](docs/workflow.md) · [Examples](examples/p/README.md) |
| **Go further** | [Modelling your system](docs/modelling.md) · [Designing invariants](docs/invariants.md) |
| **The commands** | [Checking](docs/check.md) · [Proving](docs/verify.md) |
| **When you're stuck** | [What pogo's messages mean](docs/messages.md) · [Tuning](docs/tuning.md) |
| **Look it up** | [Settings](docs/config.md) · [Installing](docs/install.md) · [Differences from P](docs/differences/README.md) |
| **How it works** | [Check](docs/how-check-works.md) · [Verify](docs/how-verify-works.md) |
| **Measurements** | [Run them yourself](docs/run-benchmarks.md) · [Against P](docs/benchmarks.md) · [Against the TLA+ tools](docs/benchmarks-tla.md) · [Against Veil](docs/pogo-or-veil.md#speed) · [TLA+ examples in P](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/README.md) |

## Stability

pogo is on its way to 1.0. Until then we try to keep the frontend as stable as possible: the P it accepts, its commands and
flags, and the keys of `.pogo.yml`. The [changelog](CHANGELOG.md) lists what does change. From 1.0 on, the frontend stays
compatible.

`pogo verify` is experimental, as are `pogo gen`, `pogo explain` and the lint rules for Go: they may change in any release, and we still find
bugs in them. If you prove a rule, check it with `pogo check` too.

## Contributing

pogo is open source but doesn't take pull requests. [Open an issue](https://github.com/pogo-p/pogo/issues/new/choose)
instead: a bug with a small P program that shows it, or a feature you need. You're free to change pogo in your own fork:
[CONTRIBUTING.md](CONTRIBUTING.md) has the setup and the tests.

Report security problems [privately](SECURITY.md).

---

<div align="center">
<sub><a href="LICENSE">MIT license</a> · <a href="SECURITY.md">Security</a> · <a href="CHANGELOG.md">Changelog</a></sub>
</div>
