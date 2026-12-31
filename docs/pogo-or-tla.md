# pogo or TLA+?

[TLA+](https://lamport.azurewebsites.net/tla/tla.html) is the best-known language for checking the design of a system. It describes
the system in mathematics. A P program, which is what pogo checks, looks more like the code you will write.

- **Choose pogo** when your system is made of parts that send each other messages, and you want to stay close to code.
- **Choose TLA+** when it isn't about messages, or when you need to search a very large model.

## Side by side

| | pogo | TLA+ |
|---|---|---|
| **You write** | machines that handle one event at a time | formulas for how the whole state may change |
| **Messages** | part of the language: each machine has an inbox | you model the network yourself |
| **Try every order, for one size** | `pogo check -x` | TLC or tlx |
| **Prove it for any size** | `pogo verify` (experimental) | TLAPS |
| **A proof is** | the facts that always hold; pogo works out the steps between them | the facts, and the steps too |
| **Something good happens in the end** | `pogo check`, for a fixed set of machines | TLC, for a fixed size |

To see the same protocol in both languages, compare
[Poll.p](https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Poll.p) with
[Poll.tla](https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Poll.tla).

## What is different in practice

**Closer to code.** In P you write states, message handlers and `if` statements. Most of it has a counterpart in the code you will
write, so the two are easy to compare.

**One file for both questions.** `pogo check -x` tries every order for a small system, and `pogo verify` proves any size, from the
same file. In TLA+ these are two tools, TLC and TLAPS, and a proof is written for TLAPS alone.

**Smaller steps.** A TLA+ step may read and change everything at once. In P a machine handles one message, and others may act in
between. That finds bugs which a spec with large steps leaves out, but there are also more states to search.
[An example, with numbers](benchmarks-tla.md#search-space).

## Speed

| | pogo | TLA+ |
|---|---|---|
| **Search**: a lock, 6 clients | 5.1 s, 2.1 GB | TLC 38 s, 4.2 GB; tlx 18 s, 6.0 GB |
| **Search**: a poll, 4 nodes | 85 s, 12 GB | TLC 704 s, 5.9 GB; tlx 39 s, 8.3 GB |
| **37 proofs**, in total | 176 s | TLAPS 1,051 s |

- For the searches, [the TLA+ spec takes the P program's steps](benchmarks-tla.md#the-same-protocols), at the same size. pogo needs fewer
  states, as it leaves out orders that can't matter: on a two-phase commit it needs 0.5 million, and the spec has 23 million.
- A usual TLA+ spec has larger steps and fewer states: it is searched sooner, and can miss bugs between the steps.
- Small proofs are quicker in TLAPS. Those that take it 5 seconds or more are quicker in pogo.

[How this was measured](benchmarks-tla.md).

## The same results

We took 58 folders of TLA+'s own examples, with 255 checks in all. Translated to P, pogo gives the expected result on 238 of them. The
other 17 aren't translated: 10 repeat another check, and 7 have no rule to check.

One of the 238 needs a smaller model than TLA+ does. For a rule about what happens in the end, a search has to come back to a state, and
logs that only grow never do.
[How pogo checks that one](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/COMPARISON.md#a-state-that-only-grows).

The [translations](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/README.md) sit beside the original specs. If you know TLA+,
they are a quick way to learn P.

## When to choose TLA+

- **Your system isn't about messages**, but about shared memory or a single algorithm. P can model shared memory as a machine that
  others ask, but each read is then two messages.
- **You want to search a model as large as possible.** A spec with large steps has fewer states, and TLC and tlx move them to disk
  when memory is full. pogo keeps them all in memory.
- **Your main rule is that something good does happen in the end**, over a state that keeps growing. `pogo verify` doesn't prove such
  rules, and `pogo check` tests them only for a fixed set of machines.

New to P? [Learn it in 10 minutes](learn-p.md).
