// Loops three deep through inlined calls, from dag-consensus/BlockDagTest.p: unrolled, each level copies the one
// inside it, and every copy's obligations once carried their own copy of the script before them.
fun Reach(refs: map[int, set[int]], v: int): set[int] {
    var seen: set[int];
    var todo: set[int];
    var u: int;
    var c: int;
    todo += (v);
    while (sizeof(todo) > 0) {
        foreach (u in todo) {
            break;
        }
        todo -= (u);
        if (!(u in seen)) {
            seen += (u);
            if (u in refs) {
                foreach (c in refs[u]) {
                    todo += (c);
                }
            }
        }
    }
    return seen;
}

fun Chain(refs: map[int, set[int]], v: int): seq[int] {
    var out: seq[int];
    var r: set[int];
    while (v > 0) {
        r = Reach(refs, v);
        out += (sizeof(out), sizeof(r));
        v = v - 1;
    }
    return out;
}

event eGo;

// The work is in a handler: verify would prove a closed entry by running it, not by the encoding shown here.
machine Tester {
    start state Start {
        entry { send this, eGo; }
        on eGo do {
            var refs: map[int, set[int]];
            refs[3] = default(set[int]);
            refs[3] += (2);
            refs[2] = default(set[int]);
            refs[2] += (1);
            assert Chain(refs, 3)[0] == 3, "reach";
        }
    }
}

Theorem T {
    invariant ran: forall (t: Tester) :: t is Start;
}
Proof P { prove T; }
