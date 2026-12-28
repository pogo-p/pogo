// A set holding a quorum is a quorum. Proving Blocked's step needs it, but an init condition holds only at the start
// (docs/differences/verify-stateless-init-conditions.md): the step is unknown, and its hint says to state it as an axiom.
event eTick;
event eSkip: (n: machine, k: int);
event eDone: (k: int, q: set[machine]);

pure isQuorum(q: set[machine]): bool;
init-condition forall (q: set[machine], s: set[machine]) :: isQuorum(q) && (forall (m: machine) :: m in q ==> m in s) ==>
    isQuorum(s);

// tallies skips per round; announces a round done once its own tally is a quorum
machine Coord {
    var seen: map[int, set[machine]];
    start state S {
        entry { send this, eTick; }
        on eTick do {
            var k: int;
            k = choose(3);
            if (!(k in seen)) {
                seen[k] = default(set[machine]);
            }
            seen[k] += (this);
            announce eSkip, (n = this, k = k);
            if (isQuorum(seen[k])) {
                announce eDone, (k = k, q = seen[k]);
            }
            send this, eTick;
        }
    }
}

spec Tally observes eSkip, eDone {
    var skippers: map[int, set[machine]];
    var done: map[int, set[machine]];
    start state S {
        on eSkip do (p: (n: machine, k: int)) {
            if (!(p.k in skippers)) {
                skippers[p.k] = default(set[machine]);
            }
            skippers[p.k] += (p.n);
        }
        on eDone do (p: (k: int, q: set[machine])) {
            done[p.k] = p.q;
        }
    }
}

init-condition Tally.skippers == default(map[int, set[machine]]) && Tally.done == default(map[int, set[machine]]);
init-condition forall (c: Coord) :: c.seen == default(map[int, set[machine]]);

pure blocked(k: int): bool = k in Tally.skippers && isQuorum(Tally.skippers[k]);

Lemma tally {
    invariant seen: forall (c: Coord, k: int, n: machine) :: k in c.seen && n in c.seen[k] ==>
        k in Tally.skippers && n in Tally.skippers[k];
    invariant done_quorum: forall (k: int) :: k in Tally.done ==> isQuorum(Tally.done[k]);
    invariant done_sub: forall (k: int, n: machine) :: k in Tally.done && n in Tally.done[k] ==>
        k in Tally.skippers && n in Tally.skippers[k];
}
Theorem Blocked {
    invariant done: forall (k: int) :: k in Tally.done ==> blocked(k);
}
Proof {
    prove tally;
    prove Blocked using tally;
}
