// Majority.tla: Boyer and Moore's majority vote. One pass over seq keeps a candidate and a count; at the end no
// value but cand can have an absolute majority. Value is MCMajority's three values (1, 2, 3) and seq any sequence
// of up to bound = 5 of them. OccurrencesBefore(v, j), the count of v in seq[1..j-1], is a ghost table fixed at
// Init by its recurrence.

event eStep;

pure value(v: int): bool = 1 <= v && v <= 3;

machine Vote {
    var sq: map[int, int]; // seq, a P keyword
    var len: int;
    var i: int;
    var cand: int;
    var cnt: int;
    var before: map[int, map[int, int]]; // before[v][j] == OccurrencesBefore(v, j), j in 1..Len(seq) + 1

    start state Run {
        entry { send this, eStep; }
        // Next: while i <= Len(seq), take seq[i]: a new candidate at count 0, else count it for or against cand
        on eStep do {
            if (i <= len) {
                if (cnt == 0) {
                    cand = sq[i];
                    cnt = 1;
                } else if (cand == sq[i]) {
                    cnt = cnt + 1;
                } else {
                    cnt = cnt - 1;
                }
                i = i + 1;
            }
            send this, eStep;
        }
    }
}

// Init: seq \in Seq(Value) (BoundedSeq: up to bound long), i = 1, cand \in Value, cnt = 0. TLA's Init as is, set by
// no start entry: verify warns that P's default values don't satisfy it.
init-condition forall (m: Vote, k: int) :: 0 <= m.len && m.len <= 5 && (k in m.sq) == (1 <= k && k <= m.len) &&
    (k in m.sq ==> value(m.sq[k]));
init-condition forall (m: Vote) :: m.i == 1 && value(m.cand) && m.cnt == 0;
// OccurrencesBefore: none before 1, and one more past each j where seq[j] = v; so never negative (OccurrencesType,
// by induction on j, which the solver doesn't do)
init-condition forall (m: Vote, v: int, j: int) :: (v in m.before) == value(v) &&
    (value(v) ==> (j in m.before[v]) == (1 <= j && j <= m.len + 1) && m.before[v][1] == 0 &&
    (j in m.before[v] ==> m.before[v][j] >= 0));
init-condition forall (m: Vote, v: int, j: int) :: value(v) && 1 <= j && j <= m.len ==>
    (m.sq[j] == v ==> m.before[v][j + 1] == m.before[v][j] + 1) &&
    (m.sq[j] != v ==> m.before[v][j + 1] == m.before[v][j]);

// TypeOK: seq \in Seq(Value), i \in 1..Len(seq) + 1, cand \in Value, cnt \in Nat; with seq and the table fixed
Theorem TypeOK {
    invariant input: forall (m: Vote, k: int) :: 0 <= m.len && (k in m.sq) == (1 <= k && k <= m.len) &&
        (k in m.sq ==> value(m.sq[k]));
    invariant table: forall (m: Vote, v: int, j: int) :: (v in m.before) == value(v) &&
        (value(v) ==> (j in m.before[v]) == (1 <= j && j <= m.len + 1) && m.before[v][1] == 0 &&
        (j in m.before[v] ==> m.before[v][j] >= 0));
    invariant recurrence: forall (m: Vote, v: int, j: int) :: value(v) && 1 <= j && j <= m.len ==>
        (m.sq[j] == v ==> m.before[v][j + 1] == m.before[v][j] + 1) &&
        (m.sq[j] != v ==> m.before[v][j + 1] == m.before[v][j]);
    invariant scan: forall (m: Vote) :: 1 <= m.i && m.i <= m.len + 1 && value(m.cand) && m.cnt >= 0;
}

// Inv: cnt is at most cand's occurrences so far, and what isn't counted for cand is matched by other values
Theorem Inv {
    invariant cand: forall (m: Vote) :: m.cnt <= m.before[m.cand][m.i] &&
        2 * (m.before[m.cand][m.i] - m.cnt) <= m.i - 1 - m.cnt;
    invariant others: forall (m: Vote, v: int) :: value(v) && v != m.cand ==> 2 * m.before[v][m.i] <= m.i - 1 - m.cnt;
}

// Correct == i > Len(seq) => \A v \in Value : 2 * Occurrences(v) > Len(seq) => v = cand
Theorem Correct {
    invariant correct: forall (m: Vote, v: int) :: m.i > m.len && value(v) && 2 * m.before[v][m.len + 1] > m.len ==>
        v == m.cand;
}

// MCMajority.cfg: INVARIANTS TypeOK Correct Inv.
Proof MCMajority_cfg {
    prove TypeOK;
    prove Inv using TypeOK;
    prove Correct using TypeOK, Inv;
}

// MajorityProof.tla: LEMMA TypeCorrect, LEMMA Correctness (Spec => []Correct, from Inv).
Proof MajorityProof_proof {
    prove TypeOK;
    prove Inv using TypeOK;
    prove Correct using TypeOK, Inv;
}
