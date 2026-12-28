// cvc5 rejects the last assert's query ("Array theory solver does not yet support write-chains connecting two
// different constant arrays"), from dag-consensus/BlockDagTest.p: verify reports it as unknown.
type tDag = (refs: map[int, int]);

fun Seq(s: set[int]): seq[int] {
    var out: seq[int];
    var u: int;
    foreach (u in s) {
        out += (sizeof(out), u);
    }
    return out;
}

fun Put(dag: tDag, v: int): tDag {
    if (true) {
        dag.refs[v] = 0;
    }
    return dag;
}

event eGo;

// The work is in a handler: verify would prove a closed entry by running it, not by the encoding shown here.
machine Tester {
    start state Start {
        entry { send this, eGo; }
        on eGo do {
            var dag: tDag;
            var s: set[int];
            s += (1);
            assert sizeof(Seq(s)) == 1;
            dag = Put(dag, 1);
            dag = Put(dag, 2);
            assert sizeof(dag.refs) == 2;
        }
    }
}

Theorem T {
    invariant ran: forall (t: Tester) :: t is Start;
}
Proof P { prove T; }
