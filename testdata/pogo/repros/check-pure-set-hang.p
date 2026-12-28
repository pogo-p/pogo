// pogo check once hung in cvc5 (one query, no output, no cap) fixing the values of a body-less pure returning a set:
// with 1 node it listed 16 tables at once; with 2 or 3 it ran past 2 minutes. From MisraReachability (a union, cup).
// Quantifiers over Node skip null, so the condition leaves null free in each cup: 2^16 tables with 2 nodes. Check
// stops at check.worlds (100) and names the init condition keeping null out; with it, there is one table.
machine Node { start state Idle {} }
pure cup(a: set[Node], b: set[Node]): set[Node];
init-condition forall (a: set[Node], b: set[Node], n: Node) :: n in cup(a, b) == (n in a || n in b);

machine Main {
    start state Init {
        entry {
            var s: set[Node];
            s += (new Node());
            s += (new Node());
            new User(s);
        }
    }
}
machine User {
    start state Init {
        entry (s: set[Node]) {
            var t: set[Node];
            t = cup(s, t);
            assert sizeof(t) == 3;
        }
    }
}
