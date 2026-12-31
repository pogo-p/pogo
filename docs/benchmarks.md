# Benchmarks

P against pogo on every one of P's own tutorials: wall time in seconds, peak memory in MB. Speedup is P's time over
pogo's.

- Machine: [a Ryzen 9 9950X3D](run-benchmarks.md#the-machine). Every run is in
  [results.tsv](https://github.com/pogo-p/pogo-testcases/blob/main/bench/p/results.tsv).
- P: the commit pinned in [Containerfile](https://github.com/pogo-p/pogo-testcases/blob/main/bench/p/Containerfile). Both tools run in that container;
  starting it isn't counted, starting .NET or Java is.
- Memory: the most that all of a run's processes, solvers included, hold together, without file caches. Sampled about
  every 20 ms, which is also how precise the times are.

## check

One test per tutorial, one in which neither tool finds a bug, 20,000 random schedules. The median of three runs, one at a
time; `p compile` isn't counted.

| Tutorial | Test | P | pogo, 1 worker | Speedup | pogo, 8 workers | Speedup |
|---|---|---:|---:|---:|---:|---:|
| 1_ClientServer | tcMultipleClients | 115.4 | 1.68 | 69x | 0.29 | 400x |
| 2_TwoPhaseCommit | tcSingleClientNoFailure | 47.4 | 0.37 | 130x | 0.06 | 790x |
| 3_EspressoMachine | tcSaneUserUsingCoffeeMachine | 38.8 | 19.8 | 2.0x | 3.16 | 12x |
| 4_FailureDetector | tcTest_FailureDetector | 56.0 | 35.5 | 1.6x | 5.99 | 9.4x |
| 5_Paxos | testBasicPaxos3on5 | 44.1 | 0.31 | 140x | 0.06 | 740x |
| 6_Raft | oneClientOneServerReliable | 60.9 | 14.9 | 4.1x | 2.38 | 26x |
| BasicPaxos (19_03_15) | testBasicConsensus | 9.81 | 0.12 | 82x | 0.04 | 250x |
| BasicPaxos (20_05_17) | tcBasicConsensus | 10.7 | 0.12 | 89x | 0.04 | 270x |
| Common/SharedMemory | testLB_1 | 38.9 | 0.31 | 130x | 0.06 | 650x |

A speedup from a run under 0.1 s is rough, as times are precise to about 0.02 s.

Not measured:

- PriorityQueue: its foreign functions are written in C#, which [pogo can't run](differences/foreign-functions.md).
- Common/Timer and Common/FailureInjector: machines the other tutorials use, with no test of their own.

Peak memory, MB:

| Tutorial | P | pogo, 1 worker | pogo, 8 workers |
|---|---:|---:|---:|
| 1_ClientServer | 190 | 25 | 28 |
| 2_TwoPhaseCommit | 199 | 25 | 28 |
| 3_EspressoMachine | 202 | 24 | 26 |
| 4_FailureDetector | 190 | 26 | 28 |
| 5_Paxos | 182 | 25 | 27 |
| 6_Raft | 244 | 27 | 29 |
| BasicPaxos (19_03_15) | 136 | 26 | 28 |
| BasicPaxos (20_05_17) | 134 | 26 | 28 |
| Common/SharedMemory | 174 | 24 | 28 |

## verify

`pogo verify` is [experimental](verify.md). 8 solver processes each, median of three runs. P's time is `p compile` with target PVerifier.

| Proof | P | pogo | Speedup | P, MB | pogo, MB |
|---|---:|---:|---:|---:|---:|
| 1_ChainReplicationVerification | 6.28 | 0.33 | 19x | 1722 | 173 |
| 2_TwoPhaseCommitVerification/Rounds | 5.78 | 1.19 | 4.9x | 1757 | 171 |
| 2_TwoPhaseCommitVerification/Single | 22.4 | 1.25 | 18x | 2191 | 146 |
| 3_RingLeaderVerification\* | can't compile | 0.18 | | | 127 |
| 4_Paxos\* | can't compile | 2.84 | | | 423 |
| 5_Consensus\* | not proven | 1.15 | | 1101 | 135 |
| 6_DistributedLock\* | 3.26 | 1.17 | 2.8x | 641 | 128 |
| 7_ShardedKV\* | 4.74 | 0.16 | 30x | 655 | 136 |
| 8_LockServer | 6.28 | 0.27 | 23x | 1451 | 125 |

\* Needed fixes: the proof as P ships it doesn't hold, so both tools ran the corrected copy in `testdata/pogo/verify`.
[What was wrong with each](differences/tutorial-verdicts.md).

- 3_RingLeaderVerification, 4_Paxos: P's compiler rejects the corrected copies, which use syntax it doesn't support.
- 5_Consensus: P gives up on `election_safety_unique_leader` after 8.8 s.
- 2_TwoPhaseCommitVerification/KeyValue isn't measured: it has a real bug, which P's verifier accepts and pogo rejects,
  and there is no corrected copy yet.
- In an earlier attempt P hung on 2_TwoPhaseCommitVerification/Rounds, idle for over a minute with 7 of 8 goals checked;
  that run was stopped and isn't in the table.

A proof that fails can take pogo longer than P, as it also searches for a counterexample.
[Where the two give different answers](differences/README.md).

To measure it yourself: `mise run bench-p`, about 40 minutes ([how](run-benchmarks.md)).
