# pogo and TLA+: speed and search space

TLA+ has three main tools, and pogo has a counterpart for each:

| | Searches every state of one small world | Proves it for any size |
|---|---|---|
| pogo | `pogo check -x` | `pogo verify` (experimental) |
| TLA+ | [TLC](https://github.com/tlaplus/tlaplus), [tlx](https://github.com/tlaplus-x/tlx) | [TLAPS](https://github.com/tlaplus/tlapm) |

- **Searching:** on five protocols with the same steps, pogo is at least 7 times faster than TLC. It is faster than tlx on four, and tlx on the
  largest. Most TLA+ specs take larger steps than a P program: they have fewer states, and can hide bugs.
- **Proving:** `pogo verify` proved 37 examples in 176 s, and TLAPS in 1,051 s. Small proofs are quicker in TLAPS, and
  proofs that take it 5 seconds or more are quicker in pogo.

What each tool finds on the same specs is in
[the comparison on tlaplus/Examples](https://github.com/pogo-p/pogo-testcases/blob/main/tlaplus/COMPARISON.md).

All runs: 8 workers, one at a time, on [a Ryzen 9 9950X3D with 32 GB](run-benchmarks.md#the-machine). Other programs were running too, so
take differences under about 20% as noise.

## The same protocols

Most TLA+ specs take larger steps than a P program does. They have fewer states, and can miss bugs that sit between the steps, so
comparing their speed with pogo's says little. These five specs take the P program's steps. Each tool answers the same question, whether the
protocol's rule holds in every order of events, at the same size and with its default settings:

| Protocol | States: TLC, tlx | States: pogo | TLC | tlx | `pogo check -x` |
|---|---|---|---|---|---|
| Two-phase commit, 10 participants: [P][commit-p], [TLA+][commit-tla] | 23.3 million | 0.5 million | 37.5 s | 13.7 s | 0.19 s |
| A lock, 6 clients: [P][lock-p], [TLA+][lock-tla] | 38.8 million | 26.7 million | 38.5 s | 18.2 s | 5.08 s |
| Leader election in a ring of 13: [P][ring-p], [TLA+][ring-tla] | 19.1 million | 6.4 million | 61.8 s | 12.5 s | 4.86 s |
| A replicated register, 3 replicas: [P][register-p], [TLA+][register-tla] | 44.3 million | 15.8 million | 60.0 s | 11.1 s | 3.74 s |
| A poll of colours, 4 nodes: [P][poll-p], [TLA+][pollqueue-tla] | 347 million | 266 million | 704 s | 39.1 s | 85.0 s |

[commit-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Commit.p
[commit-tla]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Commit.tla
[lock-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Lock.p
[lock-tla]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Lock.tla
[ring-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Ring.p
[ring-tla]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Ring.tla
[register-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Register.p
[register-tla]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Register.tla
[poll-p]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Poll.p
[poll-tla]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/Poll.tla
[pollqueue-tla]: https://github.com/pogo-p/pogo-testcases/blob/main/bench/search/PollQueue.tla

- **Speed:** pogo is 7.6 to 16 times faster than TLC, and 200 times on the commit. It is 2.6 to 3.6 times faster than tlx on the lock, the ring
  and the register, and 72 times on the commit. On the poll, tlx is 2.2 times faster than pogo.
- **States:** pogo [leaves out orders that can't matter](internals/check.md#what-the-search-leaves-out), without missing a bug. How much that saves
  depends on the protocol: most in the commit, where only the coordinator sends to the others, and least in the poll, where many send to one.
- **Memory:** on the first four, pogo takes 0.1 to 2.1 GB, TLC 4.0 to 4.3 GB and tlx 4.8 to 8.6 GB. On the poll pogo takes the
  most: 12 GB, against 5.9 and 8.3 GB. TLC and tlx move states to disk when their memory is full, and pogo doesn't. TLC and tlx may use 8 GB
  here, and pogo 12 GB. With 12 GB, tlx is no faster on the commit.
- The median of three runs, but one run of the poll. On the register, tlx takes either about 8.4 s or about 11 s.

What makes a spec take a P program's steps:

- Each machine has an inbox, and takes its messages in order.
- A step handles one message and sends one. Before each further message it sends, the other machines may move.
- A machine between two sends remembers what its handler still has to send, and nothing it won't read again.
- A step whose handler never sends goes before the steps of the machines after it, as in pogo: the other orders lead to the same states.

pogo's own rules go [further than the last one](internals/check.md#steps-apart), so it needs fewer states than the spec has.
`mise run bench-tla-same small` counts them at smaller sizes, in seconds. None of the three tools uses symmetry here.

## Search space

Written the way each language invites, the same protocol has a different number of states in each.

[Poll.tla][poll-tla] and [Poll.p][poll-p] are one small protocol, a round of
[Slush](https://github.com/pogo-p/pogo-testcases/tree/main/tlaplus/specifications/SlushProtocol): each node asks 2 others for
their colour, counts the answers, and may change its own. [PollQueue.tla][pollqueue-tla] is Poll.tla with P's way of sending messages.

| Model | States, 3 nodes | States, 4 nodes | Growth |
|---|---|---|---|
| TLA+, a node sends both queries in one step | 8,330 | 10,797,172 | 1,300× |
| TLA+, one query a step | 33,146 | 31,480,264 | 950× |
| TLA+, and each node reads its messages in order | 62,904 | 131,791,576 | 2,100× |
| TLA+, and starting the nodes takes steps | 96,046 | 170,627,524 | 1,780× |
| TLA+, and a node pauses between two sends | 262,664 | 406,442,144 | 1,550× |
| **P, one query a step** | 202,321 | 265,914,068 | 1,310× |
| P, both queries in one step | 44,433 | 115,642,364 | 2,600× |
| P, one query a step, nodes interchangeable | 34,831 | 11,185,738 | 320× |

Going down the TLA+ rows, the spec comes closer to what a P program does, and each step adds states:

- **Smaller steps.** A TLA+ action may change everything at once. In P, a machine handles one event at a time, and the
  others run in between.
- **Ordered inboxes.** The spec keeps all messages in one set, in no order. P delivers them in the order they were sent,
  so two orders of the same messages are two states.
- **Start-up.** `Init` starts every node at once. A P program creates its machines and sends each one its start.
- **Pauses.** A node sends a query, then a reminder to itself to send the next one. In P the others can run between the
  two sends.

With all four, the spec takes the P program's steps, and has more states: 30% more with 3 nodes, 53% more with 4. The rest is what pogo
leaves out by itself, the first point below.

pogo has two ways to search less:

- **Orders that can't matter** are left out, always, as are values that no code reads again. Without that the 3-node program would have
  6.2 million states, not 0.2 million ([what is left out, and why no bug is lost](internals/check.md#what-the-search-leaves-out)).
- **Interchangeable nodes** count once: two states that differ only in which node is which are the same. pogo does it by
  itself unless the program goes through a set of machines in order, as Poll.p does to start them. `//pogo:unordered`
  in the file says that order makes no difference. TLC has the same as `SYMMETRY`, not used here.

Time for the whole search, with 4 nodes:

| Tool | Model | States | Time | States a second |
|---|---|---|---|---|
| tlx | one query a step | 31,480,264 | 3.8 s | 8,201,000 |
| tlx | the last TLA+ row | 406,442,144 | 53.6 s | 7,587,000 |
| TLC | one query a step | 31,480,264 | 66.9 s | 470,000 |
| TLC | the last TLA+ row | | stopped at 300 s | |
| pogo | one query a step | 265,914,068 | 83.4 s | 3,187,000 |
| pogo | nodes interchangeable | 11,185,738 | 6.9 s | 1,622,000 |

### What the extra states are for

Bugs can sit in the steps a spec leaves out. Two bugs, in 3 nodes:

- **Early count:** a node counts once everyone it has asked *so far* has answered.
- **Silent when done:** a node that is done stops answering.

| Bug | Both queries in one step | One query a step |
|---|---|---|
| Early count | missed by TLC, tlx and pogo | found by all three |
| Silent when done | found by TLC and tlx; not run in pogo | found by all three |

The tool isn't what matters here: a TLA+ spec with small steps finds both bugs, and a P program with large ones misses
the first. The properties matter too. Slush's own models check only `TypeInvariant`, that each variable holds the right
kind of value, and with it alone TLC and tlx find neither bug.

## Proof speed

### Against TLAPS

Both prove a protocol for any number of nodes. These are the 37 translated files whose TLAPS proofs all pass:

| | `pogo verify` | TLAPS |
|---|---|---|
| Total time | 176 s | 1,051 s |
| Median time | 1.2 s | 0.7 s |
| Total CPU time | 1,240 s | 2,252 s |
| Median memory | 176 MB | 82 MB |
| Most memory | 1.3 GB | 15.7 GB |
| Faster on | 19 files | 18 files |

Where TLAPS takes 5 seconds or more, pogo is faster on all 13 files; below that, on 6 of 24. Some of them:

| Example | `pogo verify` | TLAPS |
|---|---|---|
| tcp | 70.2 s | 535.4 s |
| BPConProof | 8.1 s | 150.6 s |
| Barriers | 23.5 s | 134.8 s |
| bcastByz | 1.1 s | 30.7 s |
| Peterson | 1.3 s | 25.9 s |
| Boulanger | 16.2 s | 18.2 s |
| KeyValueStore | 2.1 s | 0.9 s |
| EWD840 | 7.6 s | 1.2 s |

- pogo's time is for the whole file, which often proves more than the TLAPS module: the properties of its TLC models too.
- A TLAPS proof is written step by step, so the provers get small questions. pogo gets the invariants and finds the steps
  itself.
- Left out: LamportMutex and EWD998, which TLAPS didn't finish in 22 GB (pogo: 2.7 s and 1.1 s, under 1 GB each); and
  PConProof, AllocatorImplementation and Elevator, whose TLAPS proofs have steps left open.

### Against TLC and tlx

A proof covers any number of nodes, a search one number, so this isn't like for like. It shows what you wait for a
verdict, on the 100 translated files with a TLC model. Each run may take 900 s and 10 GB, and one that doesn't finish counts as 900 s:

| | `pogo verify` | TLC | tlx |
|---|---|---|---|
| Total time | 585 s | 8,773 s | 4,639 s |
| Median time | 1.31 s | 0.60 s | 0.04 s |
| Median memory | 200 MB | 311 MB | 50 MB |
| Most memory | 2.0 GB | 6.3 GB | 10 GB |
| Out of time | 0 | 6 | 3 |
| Out of memory | 0 | 0 | 2 |

A small model is quicker to search. A search slows down as the model grows, and a proof doesn't, because it never lists
states. Slush's three models, which pogo proves together in 1.2 s, each tool with its default settings and its own states:

| Model | States: TLC | States: tlx | TLC | tlx |
|---|---|---|---|---|
| Small | 274,678 | 44,246 | 1.3 s | 0.1 s |
| Medium | 9,886,336 | 1,567,400 | 17 s | 0.3 s |
| Large | 244,335,240 | 9,524,892 | 746 s | 2.7 s |

It can go the other way: `tcp` takes pogo 70 s to prove, and TLC 0.4 s to search.

## What a proof costs to write

`pogo verify` needs you to write the facts that hold after every step (invariants). At the median, over 99 of these files:

| | Characters |
|---|---|
| TLA+ spec | 2,910 |
| P program | 1,826 |
| P invariants, lemmas and proofs | 3,185 |

So about two thirds of a proved P file is there for the proof. A search needs only the program and the properties.

## Running it

```sh
mise run bench-tla-same      # the same protocols: about 30 minutes and 12 GB; add small to count the states only, in seconds
mise run bench-tla-poll      # the search space: about 20 minutes and 12 GB; add 3 for 3 nodes only, in seconds
mise run bench-tla           # the translated examples: about 5 hours; add folder names for less
```

They install the TLA+ tools they need, and run from a checkout of [pogo-testcases](https://github.com/pogo-p/pogo-testcases) beside this
one ([how](run-benchmarks.md)). The numbers above are in its [bench folder](https://github.com/pogo-p/pogo-testcases/tree/main/bench):
`search/same.tsv`, `search/poll.tsv`, and `tla/results.tsv` for the translated examples.
