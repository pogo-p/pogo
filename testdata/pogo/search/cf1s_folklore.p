// cf1s_folklore.tla: one-step consensus with Byzantine faults (Dobre and Suri), Algorithm 2 lines 1-4. Each process
// sends its value, waits for N - T values and decides on N - T equal ones, else keeps its own (U0, U1); up to F turn
// Byzantine. N, T and F are the model's 4, 1 and 1.

enum tPc { V0, V1, S0, S1, D0, D1, U0, U1, BYZ }

event eStep;

pure n(): int = 4;
pure t(): int = 1;
pure f(): int = 1;
pure proc(i: int): bool = 1 <= i && i <= 4;

machine Cf1s {
    var nSnt0: int;
    var nSnt1: int;
    var nSnt0F: int;
    var nSnt1F: int;
    var nFaulty: int;
    var pc: map[int, tPc];
    var nRcvd0: map[int, int];
    var nRcvd1: map[int, int];
    // ghosts: what each process added to the four send counts (0 or 1); whether all started at V0 (Init0)
    var contrib: map[int, int];
    var allV0: bool;

    start state Run {
        entry { send this, eStep; }
        // Next: Receive, Propose, Decide or Faulty for some self, or nothing
        on eStep do {
            var self: int;
            var act: int;
            self = choose(4) + 1;
            act = choose(4);
            if (act == 0) {
                rcv(self);
            } else if (act == 1) {
                if (pc[self] == V0) {
                    pc[self] = S0;
                    nSnt0 = nSnt0 + 1;
                    contrib[self] = 1;
                } else if (pc[self] == V1) {
                    pc[self] = S1;
                    nSnt1 = nSnt1 + 1;
                    contrib[self] = 1;
                }
            } else if (act == 2) {
                decide(self);
            } else if (nFaulty < f() && pc[self] != BYZ) {
                faulty(self);
            }
            send this, eStep;
        }
    }

    // Receive: one more 0 or 1, of those sent
    fun rcv(i: int) {
        if (choose(2) == 0) {
            if (nRcvd0[i] < nSnt0 + nSnt0F) {
                nRcvd0[i] = nRcvd0[i] + 1;
            }
        } else if (nRcvd1[i] < nSnt1 + nSnt1F) {
            nRcvd1[i] = nRcvd1[i] + 1;
        }
    }

    // Decide: from S0 or S1, with N - T received: D0 or D1 on N - T equal, else U0 or U1 as proposed
    fun decide(i: int) {
        var dest: int;
        if ((pc[i] == S0 || pc[i] == S1) && nRcvd0[i] + nRcvd1[i] >= n() - t()) {
            dest = choose(4);
            if (dest == 0 && nRcvd0[i] >= n() - t()) {
                pc[i] = D0;
            } else if (dest == 1 && nRcvd1[i] >= n() - t()) {
                pc[i] = D1;
            } else if (dest == 2 && nRcvd0[i] < n() - t() && nRcvd1[i] < n() - t() && pc[i] == S0) {
                pc[i] = U0;
            } else if (dest == 3 && nRcvd0[i] < n() - t() && nRcvd1[i] < n() - t() && pc[i] == S1) {
                pc[i] = U1;
            }
        }
    }

    // Faulty: a V0 process turned Byzantine sends a 0 as faulty. The spec's V1 case reads
    // nSnt0F' = nSnt1F + 1, so with nSnt0F' = nSnt0F from the V0 case it is enabled only where
    // nSnt0F = nSnt1F + 1, leaving nSnt1F' unsaid (unchanged here); kept as written.
    fun faulty(i: int) {
        if (pc[i] == V1 && nSnt0F != nSnt1F + 1) {
            return;
        }
        if (pc[i] == V0) {
            nSnt0F = nSnt0F + 1;
            contrib[i] = 1;
        }
        pc[i] = BYZ;
        nFaulty = nFaulty + 1;
    }
}

// Init: each process at V0 or V1, nothing sent or received. TLA's Init as is, set by no start entry: verify warns that
// P's default values don't satisfy it.
init-condition forall (c: Cf1s, i: int) :: (i in c.pc) == proc(i) && (i in c.nRcvd0) == proc(i) &&
    (i in c.nRcvd1) == proc(i) && (i in c.contrib) == proc(i);
init-condition forall (c: Cf1s, i: int) :: proc(i) ==> (c.pc[i] == V0 || c.pc[i] == V1) && c.nRcvd0[i] == 0 &&
    c.nRcvd1[i] == 0 && c.contrib[i] == 0;
init-condition forall (c: Cf1s) :: c.nSnt0 == 0 && c.nSnt1 == 0 && c.nSnt0F == 0 && c.nSnt1F == 0 && c.nFaulty == 0;
init-condition forall (c: Cf1s) :: c.allV0 == (c.pc[1] == V0 && c.pc[2] == V0 && c.pc[3] == V0 && c.pc[4] == V0);

pure range(x: int): bool = 0 <= x && x <= n();

// TypeOK: pc on Proc, the send counts in 0..N, nFaulty in 0..F, the receive counts in 0..N
Theorem TypeOK {
    invariant domains: forall (c: Cf1s, i: int) :: (i in c.pc ==> proc(i)) && 1 in c.pc && 2 in c.pc && 3 in c.pc &&
        4 in c.pc && 1 in c.nRcvd0 && 2 in c.nRcvd0 && 3 in c.nRcvd0 && 4 in c.nRcvd0 && 1 in c.nRcvd1 &&
        2 in c.nRcvd1 && 3 in c.nRcvd1 && 4 in c.nRcvd1 && 1 in c.contrib && 2 in c.contrib && 3 in c.contrib &&
        4 in c.contrib;
    // each process adds at most one to the send counts, none before it leaves V0 and V1
    invariant contrib: forall (c: Cf1s, i: int) :: proc(i) ==> (c.contrib[i] == 0 || c.contrib[i] == 1) &&
        (c.pc[i] == V0 || c.pc[i] == V1 ==> c.contrib[i] == 0);
    invariant counts: forall (c: Cf1s) :: c.nSnt0 >= 0 && c.nSnt1 >= 0 && c.nSnt0F >= 0 && c.nSnt1F >= 0 &&
        c.nSnt0 + c.nSnt1 + c.nSnt0F + c.nSnt1F == c.contrib[1] + c.contrib[2] + c.contrib[3] + c.contrib[4];
    invariant faulty: forall (c: Cf1s) :: 0 <= c.nFaulty && c.nFaulty <= f();
    invariant rcvd: forall (c: Cf1s, i: int) :: proc(i) ==> 0 <= c.nRcvd0[i] && c.nRcvd0[i] <= c.nSnt0 + c.nSnt0F &&
        0 <= c.nRcvd1[i] && c.nRcvd1[i] <= c.nSnt1 + c.nSnt1F;
    invariant ranges: forall (c: Cf1s, i: int) :: range(c.nSnt0) && range(c.nSnt1) && range(c.nSnt0F) &&
        range(c.nSnt1F) && (proc(i) ==> range(c.nRcvd0[i]) && range(c.nRcvd1[i]));
}

// OneStep0_Ltl == (\A i \in Proc : pc[i] = "V0") => [](\A i \in Proc : pc[i] # "U0" /\ pc[i] # "U1" /\ pc[i] # "D1"):
// from Init0 no 1 is ever sent, so N - T received are N - T zeros
Theorem OneStep0 {
    invariant no1: forall (c: Cf1s, i: int) :: c.allV0 ==> c.nSnt1 == 0 && c.nSnt1F == 0 &&
        (proc(i) ==> c.nRcvd1[i] == 0 && (c.pc[i] == V0 || c.pc[i] == S0 || c.pc[i] == D0 || c.pc[i] == BYZ));
}

// cf1s_folklore.cfg: INVARIANT TypeOK, PROPERTY OneStep0_Ltl (a safety property: OneStep0 above); not translated:
// PROPERTY OneStep1_Ltl, a liveness property (<>), which P proofs can't state.
Proof cf1s_folklore_cfg {
    prove TypeOK;
    prove OneStep0 using TypeOK;
}
