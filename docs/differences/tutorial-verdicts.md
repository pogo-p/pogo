# Six of P's verification tutorials don't verify

P reports nine of the ten `Tutorial/Advanced` proofs as verified (all but 4_Paxos, which it rejects at the start). pogo
proves four. The other six have flaws in their models or proofs.

| Tutorial | What's wrong | What the corrected copy changes |
|---|---|---|
| 2_TwoPhaseCommitVerification/KeyValue | Real bugs: Consistency does `kv[key] += ...` on a missing key, and the coordinator sends eCommit before the eWriteResp the spec observes | No corrected copy yet |
| 3_RingLeaderVerification | May send to null: the ring ranges over `machine` | The ring ranges over `Server`; right neighbours aren't null |
| 4_Paxos | The proof's premises contradict each other, so its step proofs are vacuous. The model has bugs too | Model fixes and a new proof |
| 5_Consensus | `one_vote_per_node` covers unsent votes, so it's false and the safety proof is vacuous. May send to null | It covers sent votes only; new invariants; nodes and voters aren't null |
| 6_DistributedLock | May send to null | Every grant names a node |
| 7_ShardedKV | `unique_owner` fails at the start: `kv` maps start arbitrary. May send to null | No two nodes own a key at the start; reshards name a node |

**4_Paxos in more detail.** Its routing invariants range over unsent messages. Together they say every machine is both
an acceptor and a proposer. So even a broken Paxos "proves" `quorum_promise_implies_same_value`, which is itself
believed false for correct Paxos. The model has two more problems:

- Nothing sent `ePropose`, so safety held trivially. In the copy, each proposer proposes its initial value.
- Accepting didn't raise `highestPrepare`, so a lower ballot could overwrite a higher one and a later prepare learned
  the lower value. In the copy, accepting raises it.

Paxos is proven safe elsewhere; this tutorial's proof doesn't show it.

**Why:** P's verifier doesn't check sends to null or missing keys, checks goals at the start only for `prove default`'s
premises, and never checks premises for consistency.

**What to use:** the corrected copies are in `testdata/pogo/verify`, each change marked `// pogo:`.
[pogo-testcases](https://github.com/pogo-p/pogo-testcases/tree/main/p/Tutorial/Advanced) has the tutorials as upstream ships them.

`pogo lint` also shows that nothing sends 6_DistributedLock's `eGrant`, 7_ShardedKV's `eReshard` (in the corrected copy
too) or 8_LockServer's `eAquire` and `eRelease`. No run takes those handlers, so their invariants hold partly because
the protocol never acts.
