# pogo or Veil?

[Lean](https://lean-lang.org/) is a language for writing proofs that a computer checks. [Veil](https://github.com/verse-lab/veil) is a
library for it, made for distributed protocols: it proves most steps by itself, and you prove the rest in Lean. If you would check a
protocol in Lean, Veil is the closest to pogo.

- **Choose pogo** when you want an answer about your goroutines, workers or services, and don't want to set up or learn a proof assistant.
- **Choose Veil** when the proof itself has to be beyond doubt, or needs mathematics that a solver can't do alone.

## Side by side

| | pogo | Veil |
|---|---|---|
| **You write** | machines that handle one message at a time, in P | steps that change relations and functions, in Lean |
| **To install** | one file, ~25 MB, solver included | Lean 3.1 GB, Veil and its libraries built 1.9 GB, clang |
| **Windows** | yes | in WSL2 |
| **Try random orders** | `pogo check` | `#simulate` |
| **Try every order, for one size** | `pogo check -x` | `#model_check`, which compiles a checker for your model |
| **Prove it for any size** | `pogo verify` (experimental) | `#check_invariants` |
| **When automation can't prove it** | add a fact, or change the rule | the same, or prove it by hand in Lean |
| **Something good happens in the end** | `pogo check`, for a fixed set of machines | `#temporal_check` for a fixed size, and proofs for any size |
| **You trust** | pogo and its solver, cvc5 | the solver too, unless you turn that off: then Lean checks every step |

## Speed

### Proofs

Five protocols that both tools prove for any number of nodes. The rule is the same, but each tool has its own model of the protocol:
Veil's are its own examples, and pogo's are P's tutorials and a TLA+ example.

| Protocol | pogo | Veil |
|---|---|---|
| Leader election in a ring | 0.12 s, 112 MB | 2.03 s, 465 MB |
| Two-phase commit | 1.13 s, 187 MB | 3.83 s, 552 MB |
| A lock passed between nodes | 1.11 s, 125 MB | 2.03 s, 485 MB |
| Paxos | 2.80 s, 402 MB | 4.78 s, 609 MB |
| Peterson's mutual exclusion | 2.12 s, 302 MB | 2.88 s, 614 MB |

- pogo's models have more detail: messages, and what each machine does with one. Peterson's, for example, reads the other's flag and the turn
  in two steps, and Veil's in one. Veil's two-phase commit has nodes that fail, which pogo's doesn't.
- Starting Lean with Veil loaded takes 0.7 s of each of Veil's times.
- Veil's lock example has a mistake in an assumption, so that no step can happen and any rule holds. Both the original and
  [the corrected copy](https://github.com/pogo-p/pogo-testcases/blob/main/veil/corrected/DecentralizedLock.lean), which we timed, are in
  [pogo-testcases](https://github.com/pogo-p/pogo-testcases/tree/main/veil).

### Searches

Every order of events, for a fixed number of nodes. Both tools answer the same question: the Veil specs take the P program's steps, at the
same size, and check the same rule. pogo needs fewer states for it, as it
[leaves out orders that can't matter](internals/check.md#what-the-search-leaves-out). They are the programs of
[the comparison with TLC and tlx](benchmarks-tla.md#the-same-protocols).

| Protocol | pogo | Veil |
|---|---|---|
| Two-phase commit, 10 participants: [P][commit-p], [Veil][commit-lean] | 0.20 s, 0.1 GB, 0.5 million states | 71.6 s, 3.7 GB, 23.3 million states |
| A lock, 6 clients: [P][lock-p], [Veil][lock-lean] | 5.33 s, 2.2 GB, 26.7 million states | 67.7 s, 3.7 GB, 38.8 million states |
| Leader election in a ring of 13: [P][ring-p], [Veil][ring-lean] | 4.81 s, 0.5 GB, 6.4 million states | 71.2 s, 2.1 GB, 19.1 million states |

[commit-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Commit.p
[commit-lean]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/veil/Commit.lean
[lock-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Lock.p
[lock-lean]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/veil/Lock.lean
[ring-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Ring.p
[ring-lean]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/veil/Ring.lean

- Veil also builds a checker for each model first, and again after a change: 6 to 8 s. pogo starts at once.
- Both tools have their default settings. Veil's other way to remember states (`HAMTMapShard`) was up to 12% faster at smaller sizes, with up to
  21% more memory.

### How it was measured

The median time of three runs, and the most memory that the tool's processes held, without file caches. 8 workers or solvers each, on
[a Ryzen 9 9950X3D](run-benchmarks.md#the-machine): Veil at `d618dab` with Lean 4.36, trusting its solver, as pogo does. Every run is in
[results.tsv](https://github.com/pogo-p/pogo-testcases/blob/main/bench/veil/results.tsv).

To measure it yourself: `mise run bench-veil`, about 13 minutes once Veil is built ([how](run-benchmarks.md#veil)).

## Why pogo isn't built on Lean

pogo should be quick to install, start fast in an editor or in CI, and read programs that look like your code. Lean is made for
something else: it brings a compiler and libraries, and a model is a Lean file that is built like any other. Starting Lean with Veil
loaded takes 0.7 s before it looks at your model.

What you give up with pogo is a proof that a small, separate program checks. `pogo verify` relies on its own translation to the solver
and on cvc5 being right.

New to P? [Learn it in 10 minutes](learn-p.md).
