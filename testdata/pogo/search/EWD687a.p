// EWD687a.tla: Dijkstra and Scholten's termination detection, for MCEWD687a's network: Leader (0) and P1..P3 (1..3),
// edges e0 = <<L, P1>>, e1 = <<P1, P2>>, e2 = <<P2, P1>>, e3 = <<P2, P3>>. Each edge counts messages and acks in
// flight and each end's unacknowledged ones; a process that a message makes non-neutral joins the overlay tree under
// its sender (upEdge), and leaves it with the ack that makes it neutral again. One event per action, for any edge;
// a disabled one stutters. MCEWD687a's CONSTRAINT (every counter below MaxCounter) is a step guard: TLC doesn't go on
// from a state outside it.

event eSendMsg;
event eRcvMsg;
event eSendAck;
event eRcvAck;
event eIdle;

pure maxCounter(): int = 3;
pure proc(p: int): bool = 0 <= p && p <= 3;
pure edge(e: int): bool = 0 <= e && e <= 3;
// edge e is <<q, p>>: isSrc(e, q) and isDst(e, p)
pure isSrc(e: int, q: int): bool = (e == 0 && q == 0) || (e == 1 && q == 1) || ((e == 2 || e == 3) && q == 2);
pure isDst(e: int, p: int): bool = ((e == 0 || e == 2) && p == 1) || (e == 1 && p == 2) || (e == 3 && p == 3);

machine Network {
    var active: map[int, bool];
    var msgs: map[int, int];
    var acks: map[int, int];
    var sentUnacked: map[int, int];
    var rcvdUnacked: map[int, int];
    var upEdge: map[int, int]; // -1: NotAnEdge

    start state Run {
        entry {
            send this, eSendMsg;
            send this, eRcvMsg;
            send this, eSendAck;
            send this, eRcvAck;
            send this, eIdle;
        }
        // SendMsg(q): an active q sends a message on an out edge
        on eSendMsg do {
            var e: int;
            e = choose(4);
            if (constraint() && active[src(e)]) {
                sentUnacked[e] = sentUnacked[e] + 1;
                msgs[e] = msgs[e] + 1;
            }
            send this, eSendMsg;
        }
        // RcvMsg(p): p takes a message and becomes active; a neutral p joins the tree under the sender
        on eRcvMsg do {
            var e: int;
            var p: int;
            e = choose(4);
            p = dst(e);
            if (constraint() && msgs[e] > 0) {
                if (neutral(p)) { upEdge[p] = e; }
                msgs[e] = msgs[e] - 1;
                rcvdUnacked[e] = rcvdUnacked[e] + 1;
                active[p] = true;
            }
            send this, eRcvMsg;
        }
        // SendAck(p): p acks a message, to its parent only if it expects more or p is then neutral; a neutral p
        // leaves the tree
        on eSendAck do {
            var e: int;
            var p: int;
            e = choose(4);
            p = dst(e);
            if (constraint() && rcvdUnacked[e] > 0 && (e != upEdge[p] || rcvdUnacked[e] > 1 || quietBut(p, e))) {
                rcvdUnacked[e] = rcvdUnacked[e] - 1;
                acks[e] = acks[e] + 1;
                if (neutral(p)) { upEdge[p] = -1; }
            }
            send this, eSendAck;
        }
        // RcvAck(q)
        on eRcvAck do {
            var e: int;
            e = choose(4);
            if (constraint() && acks[e] > 0) {
                acks[e] = acks[e] - 1;
                sentUnacked[e] = sentUnacked[e] - 1;
            }
            send this, eRcvAck;
        }
        // Idle(p)
        on eIdle do {
            var p: int;
            p = choose(4);
            if (constraint() && active[p]) { active[p] = false; }
            send this, eIdle;
        }
    }

    fun src(e: int): int {
        if (e == 0) { return 0; }
        if (e == 1) { return 1; }
        return 2;
    }

    fun dst(e: int): int {
        if (e == 1) { return 2; }
        if (e == 3) { return 3; }
        return 1;
    }

    // StateConstraint: every counter below MaxCounter
    fun constraint(): bool {
        var e: int;
        while (e < 4) {
            if (msgs[e] >= maxCounter() || acks[e] >= maxCounter() || sentUnacked[e] >= maxCounter() ||
                rcvdUnacked[e] >= maxCounter()) {
                return false;
            }
            e = e + 1;
        }
        return true;
    }

    // neutral(p)
    fun neutral(p: int): bool {
        return quietBut(p, -1);
    }

    // neutral(p) but for in edge skip's unacked messages
    fun quietBut(p: int, skip: int): bool {
        var e: int;
        if (active[p]) { return false; }
        while (e < 4) {
            if (e != skip && dst(e) == p && rcvdUnacked[e] != 0) { return false; }
            if (src(e) == p && sentUnacked[e] != 0) { return false; }
            e = e + 1;
        }
        return true;
    }
}

// Init: only the leader active, every counter 0, no process in the tree. TLA's Init as is, set by no start entry:
// verify warns that P's default values don't satisfy it.
init-condition forall (m: Network, i: int) :: (i in m.active) == proc(i) && (i in m.msgs) == edge(i) &&
    (i in m.acks) == edge(i) && (i in m.sentUnacked) == edge(i) && (i in m.rcvdUnacked) == edge(i) &&
    (i in m.upEdge) == (1 <= i && i <= 3);
init-condition forall (m: Network, i: int) :: (proc(i) ==> m.active[i] == (i == 0)) &&
    (edge(i) ==> m.msgs[i] == 0 && m.acks[i] == 0 && m.sentUnacked[i] == 0 && m.rcvdUnacked[i] == 0) &&
    (1 <= i && i <= 3 ==> m.upEdge[i] == -1);

// neutral(p): idle, every message received acked, every one sent acked
pure neutral(m: Network, p: int): bool = !m.active[p] && (forall (e: int) :: edge(e) ==>
    (isDst(e, p) ==> m.rcvdUnacked[e] == 0) && (isSrc(e, p) ==> m.sentUnacked[e] == 0));
// q is p's parent in the overlay tree
pure parent(m: Network, p: int, q: int): bool = m.upEdge[p] != -1 && isSrc(m.upEdge[p], q);
// p reaches the leader by parents, in at most 3 steps (the 4 processes)
pure reach2(m: Network, p: int): bool = exists (q: int) :: 1 <= q && q <= 3 && parent(m, p, q) && parent(m, q, 0);
pure reach3(m: Network, p: int): bool = exists (q: int) :: 1 <= q && q <= 3 && parent(m, p, q) && reach2(m, q);
pure rooted(m: Network, p: int): bool = parent(m, p, 0) || reach2(m, p) || reach3(m, p);

// TypeOK: counters in Nat, upEdge NotAnEdge or an edge into its process
Theorem TypeOK {
    invariant domains: forall (m: Network, i: int) :: (i in m.active) == proc(i) && (i in m.msgs) == edge(i) &&
        (i in m.acks) == edge(i) && (i in m.sentUnacked) == edge(i) && (i in m.rcvdUnacked) == edge(i) &&
        (i in m.upEdge) == (1 <= i && i <= 3);
    invariant counters: forall (m: Network, e: int) :: edge(e) ==> m.msgs[e] >= 0 && m.acks[e] >= 0 &&
        m.sentUnacked[e] >= 0 && m.rcvdUnacked[e] >= 0;
    invariant up: forall (m: Network, p: int) :: 1 <= p && p <= 3 ==> m.upEdge[p] == -1 ||
        (edge(m.upEdge[p]) && isDst(m.upEdge[p], p));
}

// CountersConsistent: what an edge sent and isn't acked is received and unacked, acked in flight, or in flight
Theorem CountersConsistent {
    invariant consistent: forall (m: Network, e: int) :: edge(e) ==>
        m.sentUnacked[e] == m.rcvdUnacked[e] + m.acks[e] + m.msgs[e];
}

// TreeWithRoot: the processes in the overlay tree, by their parents, form a tree rooted in the leader (a parent is
// in it too, each reaches the leader), none of them neutral
Theorem TreeWithRoot {
    invariant tree: forall (m: Network, p: int) :: 1 <= p && p <= 3 && m.upEdge[p] != -1 ==> rooted(m, p) &&
        !neutral(m, p);
}

// TreeInv's strengthening: out of the tree is neutral; in it, by an edge with a message still to ack
Theorem TreeInv {
    invariant out: forall (m: Network, p: int) :: 1 <= p && p <= 3 && m.upEdge[p] == -1 ==> neutral(m, p);
    invariant unacked: forall (m: Network, p: int) :: 1 <= p && p <= 3 && m.upEdge[p] != -1 ==>
        m.rcvdUnacked[m.upEdge[p]] != 0;
}

// DT1Inv == neutral(Leader) => \A p \in Procs \ {Leader} : neutral(p)
Theorem DT1Inv {
    invariant dt1: forall (m: Network, p: int) :: neutral(m, 0) && 1 <= p && p <= 3 ==> neutral(m, p);
}

// MCEWD687a.cfg: INVARIANTS TypeOK CountersConsistent TreeWithRoot DT1Inv, MaxCounter = 3, CONSTRAINT StateConstraint;
// its PROPERTY DT2 (Terminated ~> neutral(Leader)) is liveness.
Proof MCEWD687a_cfg {
    prove TypeOK, CountersConsistent;
    prove TreeInv, TreeWithRoot using TypeOK, CountersConsistent;
    prove DT1Inv using TypeOK, CountersConsistent, TreeInv, TreeWithRoot;
}

// EWD687a_proof.tla: not translated: its TLAPS theorems (Invariant1, TreeInvariant, Safety) are for any network
// meeting EdgeFacts; the model's proof above follows them for MCEWD687a's.
