package p_test

import (
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// langCases each prove a property that rests on one construct's encoding, and fail once a mutation breaks it.
var langCases = []struct {
	name, src, old, new string
}{
	// sizeof(c) == 0 is c's emptiness, for sets and maps, either way round and negated
	{"sizeof zero", `
event e;
machine M {
    var s: set[int]; var m: map[int, int];
    start state A {
        entry { send this, e; }
        on e do { assert sizeof(s) == 0 && 0 != sizeof(m); send this, e; }
    }
}
init-condition forall (x: M) :: sizeof(x.s) == 0 && sizeof(x.m) != 0;
Theorem T { invariant empty: forall (x: M) :: sizeof(x.s) == 0 && !(sizeof(x.m) == 0); }
Proof { prove T; prove default using T; }
`, "sizeof(x.m) != 0;", "true;"},
	// a tuple of maps stored: only the attempt without cvc5's extended array solver proves it
	{"tuple of maps", `
type tState;
pure bad(s: tState): bool;
pure path(): (n: int, at: map[int, tState]);
axiom path().n >= 0 && bad(path().at[path().n]);
axiom forall (i: int) :: 0 <= i && i <= path().n ==> i in path().at;
machine Search {
    var t: int; var k: int;
    var p: (n: int, at: map[int, tState]);
    start state Begin { entry { p = path(); goto Walking; } }
    state Walking { }
}
init-condition forall (s: Search) :: s.t == 0 && s.k == 0;
Lemma zero { invariant begin: forall (s: Search) :: s is Begin ==> s.t == 0 && s.k == 0; }
Lemma ends { invariant end: forall (s: Search) :: s is Walking ==> bad(s.p.at[s.p.n + s.t]); }
Proof { prove zero; prove ends using zero; }
`, "path().n >= 0 && bad(path().at[path().n])", "path().n >= 0"},
	// a rule on what a step didn't write is proved without the solver; the same words after a write aren't the same rule
	{"kept goal", `
event eOne;
event eTwo;
machine M {
    var x: int; var y: int; var n: int;
    start state A {
        entry { send this, eOne; }
        on eOne do { n = n + 1; send this, eTwo; }
        on eTwo do { x = y; send this, eOne; }
    }
}
init-condition forall (m: M) :: m.x == 1 && m.y == 1;
Theorem T { invariant one: forall (m: M) :: m.x == 1; invariant other: forall (m: M) :: m.y >= 1 && m.y <= 1; }
Proof { prove T; }
`, "n = n + 1;", "x = n;"},
	// a message received is one fewer in flight, which makes answered stronger: the handler has to make it true
	{"received since", `
event eAsk: (from: M);
machine M {
    var got: bool;
    start state A {
        entry { send this, eAsk, (from = this,); }
        on eAsk do (q: (from: M)) { got = true; }
    }
}
init-condition forall (m: M) :: !m.got;
Theorem T {
    invariant to_self: forall (q: eAsk, m: M) :: sent q && q targets m ==> q.from == m;
    invariant answered: forall (q: eAsk) :: sent q ==> inflight q || q.from.got;
}
Proof { prove T; }
`, "got = true;", "got = got;"},
	// a start entry resetting what later invariants rest on: started says the machine sent nothing before it
	{"started", `
event e: (from: M);
machine M {
    var x: int;
    start state A {
        entry { x = -1; send this, e, (from = this,); }
        on e do (p: (from: M)) { x = 1; send this, e, (from = this,); }
    }
}
init-condition forall (m: M) :: m.x == -1;
Theorem T {
    invariant sent_started: forall (q: e) :: sent q ==> started q.from;
    invariant to_self: forall (q: e, m: M) :: sent q && q targets m ==> q.from == m;
    invariant reset_first: forall (q: e) :: sent q ==> q.from.x != -1 || inflight q;
}
Proof { prove T; prove default using T; }
`, "sent q ==> started q.from", "sent q ==> true"},
	// a machine in a receive is told from one in the same state that isn't, and which receive it is in
	{"waiting", waitingTwice, "waiting c for eOne", "c is A"},
	{"waiting for an event", waitingTwice, "waiting c for eOne", "waiting c for eTwo"},
	// a machine takes what was sent first, by way of another machine too, but for what it defers or doesn't wait for
	{"before", sentFirst, "send b(), eOne; send c(), eAsk;", "send c(), eAsk; send b(), eOne;"},
	{"before, deferred", sentFirst, "on eOne do { one = true; }", "defer eOne;"},
	{"before, by way of another", sentFirst, "&& e before y; // asks", "; // asks"},
	{"before, in a receive", receivedFirst, "case eOne: { one = true; }", ""},
	{"before, the null event", nullLast, "on eOne do { one = true; }", "defer eOne;"},
	{"before, in a loop", loopedFirst, "send b(), eOne; /* first */", ""},
	{"before, in a handler", loopedFirst, "e targets b() && e before this", "e targets this && e before this"},
	{"before, of itself", beforeLaws, "!(x before x)", "x before x"},
	{"before, transitive", beforeLaws, "x before z;", "z before x;"},
	{"before, a machine", beforeLaws, "y before m ==>", "sent y ==>"},
	// a variable, payload or pure result of type B holds a B or null, never an A
	{"machine kind typing", `
event e: (b: B);
machine B { start state S { } }
pure pick(a: machine): B;
machine A {
    var peer: B;
    start state S {
        entry { send this, e, (b = pick(this),); }
        on e do (p: (b: B)) { assert !(p.b is A); peer = p.b; send this, e, (b = pick(this),); }
    }
}
Theorem T {
    invariant notA: forall (a: A) :: !(a.peer is A);
}
Proof { prove T; }
`, "var peer: B;", "var peer: machine;"},
	// a local of type Car a loop sets is still a Car or null after it: the loop's havoc keeps the kind, as the type
	// checker does, with no `best is Car` loop invariant
	{"machine kind typing after a loop", `
event eGo;
event eStep;
machine Car { start state S { ignore eGo; } }
machine Hall {
    var cars: set[Car];
    start state S {
        on eStep do {
            var c: Car;
            var best: Car;
            var found: bool;
            foreach (c in cars)
                invariant found ==> best != default(Car);
            {
                best = c;
                found = true;
            }
            if (found) { send best, eGo; }
        }
    }
}
init-condition forall (h: Hall) :: sizeof(h.cars) == 0;
Lemma l {
    invariant go_to: forall (e: eGo, m: machine) :: sent e && e targets m ==> m is Car;
    invariant real: forall (h: Hall) :: !(default(Car) in h.cars);
}
Proof P { prove l; }
`, "var best: Car;", "var best: machine;"},
	// in a proof, m: machine may be looked up in a set[Car]: its members are Cars only as the proof shows them so
	{"machine in a set of a kind", `
event eGo;
machine Car { start state S { ignore eGo; } }
machine Hall {
    var cars: set[Car];
    start state S {
        on eGo do {
            var c: Car;
            foreach (c in cars) { send c, eGo; }
        }
    }
}
init-condition forall (h: Hall) :: h.cars == default(set[Car]);
Lemma l {
    invariant cars_are_cars: forall (h: Hall, m: machine) :: m in h.cars ==> m is Car;
    invariant to_cars: forall (e: eGo, m: machine) :: inflight e && e targets m ==> m is Car || m is Hall;
}
Proof P { prove l; }
`, "init-condition forall (h: Hall) :: h.cars == default(set[Car]);", ""},
	// choose(keys(m)) is a key of m, which one not the default map has
	{"choose keys of a nonempty map", `
event eGo;
machine M {
    var m: map[int, int];
    var got: int;
    start state S {
        on eGo do {
            if (m != default(map[int, int])) {
                got = choose(keys(m));
                assert got in m;
            }
        }
    }
}
Lemma l { invariant t: true; }
Proof P { prove l; }
`, "if (m != default(map[int, int]))", "if (true)"},
	// choose(values, fair) is any of values, not only the fair ones
	{"choose with fair values", `
event eGo;
machine M {
    var all: set[int];
    var fair: set[int];
    var got: int;
    start state S {
        on eGo do {
            if (sizeof(all) > 0) {
                got = choose(all, fair);
                assert got in all;
            }
        }
    }
}
Lemma l { invariant t: true; }
Proof P { prove l; }
`, "assert got in all;", "assert got in fair;"},
	// a foreach's visited set: what it holds the loop did for each element, and at the end it is the whole set
	{"foreach visited", `
event eGo;
event ePing;
machine Node { start state S { ignore ePing; } }
machine Hub {
    var peers: set[Node];
    var done: bool;
    start state S {
        on eGo do {
            var p: Node;
            foreach (p in peers)
                invariant forall (q: Node) :: q in visited ==> exists (e: ePing) :: sent e && e targets q;
            {
                send p, ePing;
            }
            done = true;
        }
    }
}
init-condition forall (h: Hub) :: !h.done && !(default(Node) in h.peers);
Lemma l {
    invariant real: forall (h: Hub) :: !(default(Node) in h.peers);
    invariant pinged: forall (h: Hub, q: Node) :: h.done && q in h.peers ==> exists (e: ePing) :: sent e && e targets q;
}
Proof P { prove l; }
`, "q in visited ==>", "q in peers ==>"},
	// old(x) in a foreach invariant is x as the loop began: n only grows from there
	{"foreach old", `
event eGo;
machine M {
    var xs: set[int];
    var n: int;
    start state S {
        on eGo do {
            var k: int;
            foreach (k in xs)
                invariant n >= old(n);
            {
                n = n + 1;
            }
        }
    }
}
init-condition forall (m: M) :: m.n == 0;
Lemma l { invariant nonneg: forall (m: M) :: m.n >= 0; }
Proof P { prove l; }
`, "n >= old(n);", "n >= old(n) - 1;"},
	// a two-index invariant over seqs in a map of maps, kept by a handler that writes another variable: incremental
	// cvc5 left it unknown
	{"frame of a nested map", `
enum tType { REQ, ACK }
type tMsg = (mtype: tType, clock: int);
event e;
machine M {
    var s: map[int, map[int, seq[tMsg]]];
    var n: int;
    start state A {
        entry { send this, e; }
        on e do { n = n + 1; send this, e; }
    }
}
init-condition forall (m: M) :: sizeof(m.s) == 0;
pure atMostOne(s: seq[tMsg], t: tType): bool = forall (i: int, j: int) ::
    0 <= i && i < sizeof(s) && 0 <= j && j < sizeof(s) && s[i].mtype == t && s[j].mtype == t ==> i == j;
Theorem T {
    invariant one: forall (m: M, p: int, q: int) :: p in m.s && q in m.s[p] ==> atMostOne(m.s[p][q], REQ);
}
Proof { prove T; }
`, "sizeof(m.s) == 0", "sizeof(m.s) >= 0"},
	// past an assert the run has it: proved under X's command, it gives Y's command x >= 0, which Y alone can't show
	{"assert holds past it", `
event e;
machine M {
    var x: int; var y: int;
    start state A {
        entry { send this, e; }
        on e do {
            x = x + 1;
            assert x >= 0;
            y = x;
            send this, e;
        }
    }
}
init-condition forall (m: M) :: m.x == 0 && m.y == 0;
Theorem X { invariant x: forall (m: M) :: m.x >= 0; }
Theorem Y { invariant y: forall (m: M) :: m.y >= 0; }
Proof { prove X; prove Y; }
`, "assert x >= 0;", "assert x >= -1;"},
	// a seq read out of a map is one a program can hold: its length isn't negative, so appending is in range
	{"seq in a map", `
event e;
machine M {
    var net: map[int, map[int, seq[int]]];
    start state A {
        entry { send this, e; }
        on e do {
            if (1 in net && 2 in net[1]) { net[1][2] += (sizeof(net[1][2]), 5); }
            send this, e;
        }
    }
}
init-condition forall (m: M) :: sizeof(m.net) == 0;
Theorem T { invariant t: forall (m: M) :: true; }
Proof { prove T; }
`, "(sizeof(net[1][2]), 5)", "(sizeof(net[1][2]) + 1, 5)"},
	// a small sizeof bound names that many distinct members: a set whose members are all bad has at most one
	{"sizeof bounds members", `
event e;
machine M {
    var s: set[int]; var n: int; var bad: int;
    start state A {
        entry { send this, e; }
        on e do {
            var r: set[int];
            r = s;
            if (choose(2) == 0 && !(bad in r)) { r += (bad); }
            if (sizeof(r) >= 2) { n = 1; }
            s = r;
            send this, e;
        }
    }
}
init-condition forall (m: M) :: sizeof(m.s) == 0 && m.n == 0;
Theorem T {
    invariant only: forall (m: M, x: int) :: x in m.s ==> x == m.bad;
    invariant small: forall (m: M) :: sizeof(m.s) <= 1 && m.n == 0;
}
Proof { prove T; }
`, "sizeof(r) >= 2", "sizeof(r) >= 1"},
	// sizeof against 0 or 1 only tests emptiness: proved by equality with the empty set, no size facts
	{"sizeof emptiness tests", `
event e;
machine M {
    var s: set[int]; var n: int;
    start state A {
        entry { send this, e; }
        on e do { s += (1); n = n + 1; send this, e; }
    }
}
init-condition forall (m: M) :: sizeof(m.s) <= 0 && m.n == 0;
Theorem T {
    invariant filled: forall (m: M) :: m.n > 0 ==> sizeof(m.s) > 0 && 1 <= sizeof(m.s) && !(sizeof(m.s) < 1) && 0 < sizeof(m.s);
    invariant counted: forall (m: M) :: m.n >= 0;
    invariant emptyAtStart: forall (m: M) :: m.n == 0 ==> 0 == sizeof(m.s) && 1 > sizeof(m.s);
}
Proof { prove T; }
`, "s += (1);", "s -= (1);"},
	// size facts on a sized collection's writes: an add or map write only when empty keeps it at most one key
	{"sizeof after guarded writes", `
event e;
machine M {
    var w: set[int]; var g: map[int, int];
    start state A {
        entry { send this, e; }
        on e do {
            if (sizeof(w) == 0) { w += (1); }
            if (sizeof(g) == 0) { g[3] = 4; } else { g -= (3); }
            send this, e;
        }
    }
}
init-condition forall (m: M) :: sizeof(m.w) == 0 && sizeof(m.g) == 0;
Theorem T { invariant small: forall (m: M) :: sizeof(m.w) <= 1 && sizeof(m.g) <= 1; }
Proof { prove T; }
`, "if (sizeof(w) == 0) { w += (1); }", "w += (sizeof(w) + 1);"},
	// sizeof under a quantifier: the collection's keys are described for every collection of its sort
	{"sizeof under a quantifier", `
event e;
machine M {
    var s: set[int]; var n: int;
    start state A {
        entry { send this, e; }
        on e do { if (n < 3) { s += (n); n = n + 1; } send this, e; }
    }
}
init-condition forall (m: M) :: sizeof(m.s) == 0 && m.n == 0;
Theorem T { invariant small: forall (m: M, i: int) :: 0 <= m.n && (i in m.s ==> 0 <= i && i < m.n); }
Proof { prove T; }
`, "sizeof(m.s) == 0", "sizeof(m.s) == 1"},
	// sets and maps keyed by any cast to a key type: every key must hold one; null stays any's own
	{"set cast out of any", `
event e;
machine Main {
    var s: set[any]; var t: set[int];
    start state A {
        entry { send this, e; }
        on e do {
            s = default(set[any]); s += (4); t = s as set[int]; assert 4 in t;
        }
    }
}
Theorem T { invariant ok: forall (m: machine) :: m == m; }
Proof { prove T; }
`, "s += (4);", `s += ("x");`},
	{"map cast out of any keys", `
event e;
machine Main {
    var m: map[any, int]; var t: map[int, int];
    start state A {
        entry { send this, e; }
        on e do {
            m = default(map[any, int]); m[2] = 9; t = m as map[int, int]; assert t[2] == 9;
        }
    }
}
Theorem T { invariant ok: forall (m: machine) :: m == m; }
Proof { prove T; }
`, "m[2] = 9;", "m[true] = 9;"},
	{"a null key through any", `
event e;
machine Main {
    var s: set[machine]; var t: set[any]; var u: set[machine];
    start state A {
        entry { send this, e; }
        on e do {
            s = default(set[machine]); s += (null); t = s as set[any]; assert null in t; u = t as set[machine]; assert null in u;
        }
    }
}
Theorem T { invariant ok: forall (m: machine) :: m == m; }
Proof { prove T; }
`, "s += (null);", "s += (this);"},
	// a nested collection cast; the mutation's check outruns cvc5's own time limit, so the watchdog ends it
	{"nested seq cast", `
event e;
machine Main {
    var s: seq[seq[any]]; var t: seq[seq[int]];
    start state A {
        entry { send this, e; }
        on e do {
            var u: seq[any];
            s = default(seq[seq[any]]);
            u = default(seq[any]);
            u += (0, 1);
            s += (0, u);
            t = s as seq[seq[int]];
            assert t[0][0] == 1;
        }
    }
}
Theorem T { invariant ok: forall (m: machine) :: m == m; }
Proof { prove T; }
`, "u += (0, 1);", "u += (0, false);"},
	// the left side of && and || guards the checks on the right, as P never evaluates it otherwise
	{"&& guards a division", `
event eGo;
machine Main {
    var a: int; var b: int;
    start state Init {
        entry { send this, eGo; }
        on eGo do {
            if (b != 0 && a / b > 1) { a = 0; }
        }
    }
}
Theorem T { invariant ok: forall (m: machine) :: m == m; }
Proof { prove T; }
`, "b != 0 && a / b", "b != 1 && a / b"},
	{"|| guards a division", `
event eGo;
machine Main {
    var a: int; var b: int;
    start state Init {
        entry { send this, eGo; }
        on eGo do {
            if (b == 0 || a / b > 1) { a = 0; }
        }
    }
}
Theorem T { invariant ok: forall (m: machine) :: m == m; }
Proof { prove T; }
`, "b == 0 || a / b", "b == 1 || a / b"},
	// % and casts over bound variables stay inside their quantifier or pure body
	{"bound division and cast", `
pure f(a: any): bool = (a as int) >= 0 || (a as int) < 0;
Theorem T {
    invariant even: forall (x: int) :: 0 <= x ==> (x + x) % 2 == 0;
    invariant cast: forall (a: any) :: f(a);
}
Proof P { prove T; }
`, "(x + x) % 2 == 0", "(x + 1) % 2 == 0"},
	{"seq append and index", `
event e;
machine M {
    var s: seq[int];
    start state A {
        entry { send this, e; }
        on e do { s += (sizeof(s), 5); send this, e; }
    }
}
init-condition forall (a: M) :: sizeof(a.s) == 0;
Theorem T { invariant fives: forall (a: M, i: int) :: 0 <= i && i < sizeof(a.s) ==> a.s[i] == 5; }
Proof { prove T; }
`, "s += (sizeof(s), 5);", "s += (0, 4);"},
	{"seq assign, remove and in", `
event e;
machine M {
    var s: seq[int];
    var b: bool;
    start state A {
        entry { send this, e; }
        on e do {
            s += (0, 1);
            s[0] = 7;
            s += (0, 2);
            s -= (0);
            b = 7 in s;
            send this, e;
        }
    }
}
init-condition forall (a: M) :: a.b;
Theorem T { invariant has_seven: forall (a: M) :: a.b; }
Proof { prove T; }
`, "s[0] = 7;", "s[0] = 8;"},
	// a FIFO: removing the head shifts every index, which cvc5's own seqs never proved; a LIFO breaks the order
	{"seq as a queue", `
event e;
machine M {
    var q: seq[int];
    var n: int;
    var out: int;
    start state A {
        entry { send this, e; }
        on e do {
            if ($) {
                n = n + 1;
                q += (sizeof(q), n);
            } else if (sizeof(q) > 0) {
                assert q[0] > out;
                out = q[0];
                q -= (0);
            }
            send this, e;
        }
    }
}
init-condition forall (m: M) :: sizeof(m.q) == 0 && m.n == 0 && m.out == 0;
Theorem T {
    invariant counts: forall (m: M) :: 0 <= m.out && m.out <= m.n;
    invariant bounds: forall (m: M, i: int) :: 0 <= i && i < sizeof(m.q) ==> m.out < m.q[i] && m.q[i] <= m.n;
    invariant ordered: forall (m: M, i: int, j: int) :: 0 <= i && i < j && j < sizeof(m.q) ==> m.q[i] < m.q[j];
}
Proof { prove T; }
`, "q -= (0);", "q -= (sizeof(q) - 1);"},
	// insert and remove undo each other under P's ==, which needs defaults past a seq's end
	{"seq insert then remove", `
event e;
machine M {
    var q: seq[int];
    start state A {
        entry { send this, e; }
        on e do {
            var r: seq[int];
            r = q;
            q += (0, 7);
            q -= (0);
            assert q == r;
            q += (sizeof(q), 3);
            q -= (sizeof(q) - 1);
            assert q == r;
            send this, e;
        }
    }
}
Theorem T { invariant trivial: forall (m: M) :: m == m; }
Proof { prove T; }
`, "q -= (0);", "q -= (1);"},
	{"foreach over a seq", `
event e;
machine M {
    var s: seq[int];
    var t: int;
    start state A {
        entry { send this, e; }
        on e do {
            var x: int;
            t = 0;
            foreach (x in s)
                invariant t >= 0;
            {
                if (x > 0) { t = t + x; }
            }
            send this, e;
        }
    }
}
init-condition forall (a: M) :: a.t == 0;
Theorem T { invariant nonneg: forall (a: M) :: a.t >= 0; }
Proof { prove T; }
`, "if (x > 0) { t = t + x; }", "t = t - 1;"},
	{"while with break and continue", `
event e;
machine M {
    var i: int;
    start state A {
        entry { send this, e; }
        on e do {
            i = 0;
            while (true) {
                i = i + 1;
                if (i < 3) { continue; }
                if (i > 5) { break; }
            }
            send this, e;
        }
    }
}
init-condition forall (a: M) :: a.i == 0;
Theorem T { invariant big: forall (a: M) :: a.i == 0 || a.i > 5; }
Proof { prove T; }
`, "if (i > 5) { break; }", "if (i > 0) { break; }"},
	{"return inside foreach", `
event e;
machine M {
    var s: set[int];
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { x = first(); send this, e; }
    }
    fun first(): int {
        var y: int;
        foreach (y in s) { if (y > 0) { return y; } }
        return 1;
    }
}
init-condition forall (a: M) :: a.x == 1;
Theorem T { invariant pos: forall (a: M) :: a.x > 0; }
Proof { prove T; }
`, "if (y > 0) { return y; }", "return y;"},
	{"foreach over map keys", `
event e;
machine M {
    var m: map[int, int];
    start state A {
        entry { send this, e; }
        on e do {
            var k: int;
            var next: map[int, int];
            next = m;
            foreach (k in keys(m))
                invariant forall (q: int) :: q in next == q in m;
            {
                next[k] = m[k] + 1;
            }
            m = next;
            send this, e;
        }
    }
}
init-condition forall (a: M, q: int) :: q in a.m == (q == 0 || q == 1);
Theorem T { invariant two_keys: forall (a: M, q: int) :: q in a.m == (q == 0 || q == 1); }
Proof { prove T; }
`, "next[k] = m[k] + 1;", "next[k + 5] = 0;"},
	{"new", `
event e;
machine W { start state A { } }
machine Main {
    var n: machine;
    var made: bool;
    start state A {
        entry { send this, e; }
        on e do { n = new W(); made = true; send this, e; }
    }
}
init-condition forall (a: Main) :: !a.made;
Theorem T { invariant made_w: forall (a: Main) :: a.made ==> a.n is W; }
Proof { prove T; }
`, "n = new W();", "n = new Main();"},
	{"any and as", `
event e;
machine M {
    var a: any;
    var n: int;
    start state A {
        entry { send this, e; }
        on e do { a = 3; n = a as int; send this, e; }
    }
}
init-condition forall (m: M) :: m.n == 3;
Theorem T { invariant three: forall (m: M) :: m.n == 3; }
Proof { prove T; }
`, "a = 3;", "a = 4;"},
	{"a failing cast from any", `
event e;
machine M {
    var a: any;
    var n: int;
    start state A {
        entry { send this, e; }
        on e do { a = 3; if (a != null) { n = a as int; } send this, e; }
    }
}
Theorem T { invariant trivial: forall (m: M) :: m == m; }
Proof { prove T; }
`, "a = 3;", "a = true;"},
	{"seq of any from seq of int", `
event e;
machine M {
    var s: seq[any];
    var n: int;
    start state A {
        entry { send this, e; }
        on e do {
            var t: seq[int];
            t += (0, 5);
            s = t;
            n = s[0] as int;
            send this, e;
        }
    }
}
init-condition forall (m: M) :: m.n == 5;
Theorem T { invariant five: forall (m: M) :: m.n == 5; }
Proof { prove T; }
`, "t += (0, 5);", "t += (0, 6);"},
	{"sending an event value", `
event e;
event f: (n: int);
event g: (n: int);
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { sendTo(this, f, 3); }
        on f do (p: (n: int)) { x = p.n; send this, e; }
        on g do (p: (n: int)) { x = -1; send this, e; }
    }
    fun sendTo(t: machine, ev: event, n: int) { send t, ev, (n = n,); }
}
init-condition forall (a: M) :: a.x == 0;
Theorem T {
    invariant pos: forall (a: M) :: a.x >= 0;
    invariant no_g: forall (l: g) :: !inflight l;
    invariant f_three: forall (l: f) :: inflight l ==> l.n == 3;
}
Proof { prove T; }
`, "sendTo(this, f, 3);", "sendTo(this, g, 3);"},
	{"sizeof and keys of a map", `
event e;
machine M {
    var m: map[int, int];
    var n: int;
    start state A {
        entry { send this, e; }
        on e do {
            m = default(map[int, int]);
            m[4] = 1;
            n = sizeof(m) + sizeof(keys(m)) + keys(m)[0];
            send this, e;
        }
    }
}
init-condition forall (a: M) :: a.n == 6;
Theorem T { invariant six: forall (a: M) :: a.n == 6; }
Proof { prove T; }
`, "m[4] = 1;", "m[3] = 1;"},
	{"a checked cast of a collection", `
event e;
machine M {
    var s: seq[any];
    var t: seq[int];
    start state A {
        entry { send this, e; }
        on e do {
            s = default(seq[any]);
            s += (0, 1);
            t = s as seq[int];
            send this, e;
        }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`, "s += (0, 1);", "s += (0, true);"},
	{"null in a tuple, and an enum's number", `
enum Color { Red = 2, Blue = 7 }
event e;
machine M {
    var p: (m: machine, n: int);
    start state A {
        entry { send this, e; }
        on e do { p = (m = null, n = Blue to int); send this, e; }
    }
}
init-condition forall (a: M) :: a.p.n == 7;
Theorem T { invariant seven: forall (a: M) :: a.p.n == 7; }
Proof { prove T; }
`, "n = Blue to int", "n = Red to int"},
	{"doubles round as Go's do", `
event e;
machine M {
    var f: float;
    start state A {
        entry { send this, e; }
        on e do {
            f = 0.1 + 0.2;
            assert f != 0.3 && (f * 10.0) to int == 3 && 7.5 % 2.0 == 1.5 && 3 to float == 3.0;
            send this, e;
        }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`, "f = 0.1 + 0.2;", "f = 0.3;"},
	{"strings concatenate and compare", `
event e;
machine M {
    var s: string;
    start state A {
        entry { send this, e; }
        on e do { s = "ab" + "c"; send this, e; }
    }
}
init-condition forall (a: M) :: a.s == "abc";
Theorem T { invariant abc: forall (a: M) :: a.s == "abc" && a.s < "abd" && a.s > "ab"; }
Proof { prove T; }
`, `s = "ab" + "c";`, `s = "ab" + "d";`},
	{"integer division truncates", `
event e;
machine M {
    var n: int;
    start state A {
        entry { send this, e; }
        on e do { n = -7 / 2 + -7 % 2; send this, e; }
    }
}
init-condition forall (a: M) :: a.n == -4;
Theorem T { invariant four: forall (a: M) :: a.n == -4; }
Proof { prove T; }
`, "n = -7 / 2", "n = -7 / 3"},
	{"a test param is any value", `
param g: int;
event e;
machine M {
    var n: int;
    start state A {
        entry { send this, e; }
        on e do { n = g - g; send this, e; }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant zero: forall (a: M) :: a.n == 0; }
Proof { prove T; }
`, "n = g - g;", "n = g - 1;"},
	{"a call that leaves the handler, inside an expression", `
event e;
machine M {
    var n: int;
    start state A {
        entry { send this, e; }
        on e do { n = f() + 1; }
    }
    state B { ignore e; }
    fun f(): int { g(); return 1; }
    fun g() { goto B; }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant zero: forall (a: M) :: a.n == 0; }
Proof { prove T; }
`, "goto B;", "n = 2;"},
	{"a set of sets", `
event e;
machine M {
    var ss: set[set[int]];
    var n: int;
    start state A {
        entry { send this, e; }
        on e do {
            var s: set[int];
            s += (1);
            ss = default(set[set[int]]);
            ss += (s);
            n = sizeof(ss);
            if (s in ss) { n = n + 1; }
            send this, e;
        }
    }
}
init-condition forall (a: M) :: a.n == 2;
Theorem T { invariant two: forall (a: M) :: a.n == 2; }
Proof { prove T; }
`, "ss += (s);", "ss += (default(set[int]));"},
	{"recursion keeps what it can't change", `
event e;
machine M {
    var n: int;
    var k: int;
    start state A {
        entry { send this, e; }
        on e do { k = 5; n = f(3); send this, e; }
    }
    fun f(i: int): int { if (i <= 0) { return 0; } return f(i - 1); }
}
init-condition forall (a: M) :: a.k == 5;
Theorem T { invariant five: forall (a: M) :: a.k == 5; }
Proof { prove T; }
`, "k = 5;", "k = 6;"},
	{"a function is checked deeper than its calls are followed", `
machine M {
    start state A { entry { f(20); } }
    fun f(n: int) { if (n > 0) { assert n >= 1; g(n - 1); } }
    fun g(n: int) { if (n > 0) { assert 7 / n >= 0; f(n - 1); } assert n >= 0 || n < 0; }
}
Proof { prove default; }
`, "assert n >= 1;", "assert n >= 3;"},
	{"an assert that a function begins with holds deeper too", `
machine M {
    var k: int;
    start state A { entry { if (k > 0) { f(k, k); } } }
    fun f(n: int, d: int) { var x: int; assert d > 0; x = n / d; if (n > 0) { f(n - 1, d); x = 7 / d; } }
}
Proof { prove default; }
`, "f(n - 1, d)", "f(n - 1, d - 1)"},
	{"what follows a receive deep in recursion", `
event e;
machine M {
    start state A { entry { f(20); } on e do { } }
    fun f(n: int) { if (n > 0) { f(n - 1); send this, e; receive { case e: { if (n > 0) { assert 7 / n >= 0; } } } } }
}
Proof { prove default; }
`, "if (n > 0) { assert", "if (n > -2) { assert"},
	{"a spec's entries going round", `
event e;
spec S observes e {
    var left: int;
    start state A { on e do { left = 20; goto B, 20; } }
    state B { entry (n: int) { if (left > 0) { assert left >= 1; left = left - 1; goto C; } } ignore e; }
    state C { entry { goto B, left; } ignore e; }
}
machine M { start state A { entry { announce e; } ignore e; } }
Proof { prove default; }
`, "assert left >= 1;", "assert left >= 2;"},
	{"an event raised in recursion, by its own handler too", `
event e;
event r;
spec S observes e {
    var v: int;
    start state A {
        on e do { v = 0; f(9); }
        on r do { if (v < 9) { assert v < 9; v = v + 1; f(9); } }
    }
    fun f(n: int) { if (n > 0) { f(n - 1); } else { raise r; } print "f"; }
}
machine M { start state A { entry { announce e; } ignore e, r; } }
Proof { prove default; }
`, "assert v < 9;", "assert v < 8;"},
	{"receive, then the rest of the block", `
event ping: (v: int);
machine M {
    var got: int;
    start state A {
        entry {
            send this, ping, (v = 7,);
            receive { case ping: (p: (v: int)) { got = p.v; } }
            got = got + 1;
        }
    }
}
init-condition forall (a: M) :: a.got == 0;
Theorem T {
    invariant g: forall (a: M) :: a.got == 0 || a.got == 8;
    invariant p: forall (l: ping) :: inflight l ==> l.v == 7;
}
Proof { prove T; }
`, "got = got + 1;", "got = got + 2;"},
	{"a receive case's variables shadow those around it", `
event ping: (v: int);
event eGo;
machine M {
    var got: int;
    start state A {
        entry {
            var r: int;
            var i: int;
            while (i < 2) {
                send this, eGo;
                receive { case eGo: { var r: bool; r = true; if (r) { i = i + 1; } } }
            }
            send this, ping, (v = 7,);
            receive { case ping: (p: (v: int)) { var s: int; s = p.v; r = s; } }
            got = r;
        }
    }
}
init-condition forall (a: M) :: a.got == 0;
Theorem T {
    invariant g: forall (a: M) :: a.got == 0 || a.got == 7;
    invariant p: forall (l: ping) :: inflight l ==> l.v == 7;
}
Proof { prove T; }
`, "var s: int; s = p.v; r = s;", "var r: int; r = p.v;"},
	{"receive in a function called in a loop", `
event ping: (v: int);
machine M {
    var got: int;
    start state A {
        entry {
            while (true) {
                send this, ping, (v = 7,);
                got = waitFor();
            }
        }
    }
    fun waitFor(): int {
        var r: int;
        receive { case ping: (p: (v: int)) { r = p.v; } }
        return r;
    }
}
init-condition forall (a: M) :: a.got == 0;
Theorem T {
    invariant g: forall (a: M) :: a.got == 0 || a.got == 7;
    invariant p: forall (l: ping) :: inflight l ==> l.v == 7;
}
Proof { prove T; }
`, "return r;", "return r + 1;"},
	{"receive in a call without a result, and in its argument", `
event ping: (v: int);
machine M {
    var got: int;
    start state A {
        entry {
            keep(waitFor());
            assert got == 14;
        }
        ignore ping;
    }
    fun waitFor(): int {
        var r: int;
        send this, ping, (v = 7,);
        receive { case ping: (p: (v: int)) { r = p.v; } }
        return r;
    }
    fun keep(first: int) {
        assert first == 7;
        send this, ping, (v = 7,);
        receive { case ping: (p: (v: int)) { got = 2 * p.v; } }
    }
}
Theorem T { invariant p: forall (l: ping) :: inflight l ==> l.v == 7; }
Proof { prove T; prove default using T; }
`, "return r;", "return r + 1;"},
	{"receive in an exit and a with", `
event ping: (v: int);
event go;
machine M {
    var got: int;
    start state A {
        entry { send this, ping, (v = 3,); send this, ping, (v = 4,); send this, go; }
        exit { var r: int; r = take(); got = got + r; }
        on go goto B with { var r: int; r = take(); got = got + r; }
    }
    state B { entry { got = got * 10; } }
    fun take(): int {
        var r: int;
        receive { case ping: (p: (v: int)) { r = p.v; } }
        return r;
    }
}
init-condition forall (a: M) :: a.got == 0;
Theorem T {
    invariant g: forall (a: M) :: a.got >= 0;
    invariant p: forall (l: ping) :: inflight l ==> l.v > 0;
}
Proof { prove T; }
`, "exit { var r: int; r = take(); got = got + r; }", "exit { var r: int; r = take(); got = got - r; }"},
	{"a handler's argument for an event without payload is null", `
event e;
machine M {
    var m: machine;
    var n: int;
    start state A {
        entry { send this, e; }
        on e do (x: machine) { m = x; if (m == null) { n = 1; } send this, e; }
    }
}
init-condition forall (a: M) :: a.n == 1;
Theorem T { invariant one: forall (a: M) :: a.n == 1; }
Proof { prove T; }
`, "n = 1;", "n = 2;"},
	{"comparing with an any inside a tuple checks the wrapped sort", `
event e;
machine M {
    var x: any;
    start state A {
        entry { send this, e; }
        on e do { x = "s"; assert !((5, 1) == (x, 1)); assert !((x, 1) == (5, 1)); send this, e; }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`, "x = \"s\";", "x = 5;"},
	{"receive inside foreach over a seq", `
event eGo;
machine M {
    var n: int;
    start state A {
        entry {
            var xs: seq[int];
            var x: int;
            xs += (0, 1);
            xs += (1, 2);
            foreach (x in xs) {
                send this, eGo;
                receive { case eGo: { n = n + 1; } }
            }
        }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant nonneg: forall (a: M) :: a.n >= 0; }
Proof { prove T; }
`, "n = n + 1;", "n = n - 1;"},
	{"receive inside foreach over a set, then break", `
event eGo;
machine M {
    var n: int;
    start state A {
        entry {
            var xs: set[int];
            var x: int;
            xs += (1);
            xs += (2);
            foreach (x in xs) {
                send this, eGo;
                receive { case eGo: { n = n + 1; } }
                if (n > 5) { break; }
            }
            n = n + 1;
        }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant nonneg: forall (a: M) :: a.n >= 0; }
Proof { prove T; }
`, "            n = n + 1;\n        }", "            n = n - 3;\n        }"},
	{"receive in a tail-recursive function", `
event eGo;
machine M {
    var n: int;
    start state A {
        entry { again(3); }
    }
    fun again(k: int) {
        if (k > 0) {
            send this, eGo;
            receive { case eGo: { n = n + 1; } }
            again(k - 1);
        }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant nonneg: forall (a: M) :: a.n >= 0; }
Proof { prove T; }
`, "n = n + 1;", "n = n - 1;"},
	{"receive in calls inside expressions", `
event eGo: int;
machine M {
    var n: int;
    start state A {
        entry {
            n = ask(1) + n;
            if (ask(2) > 0) { n = n + 1; }
            while (ask(n) < 0) { n = n + 1; }
        }
    }
    fun ask(v: int): int {
        var r: int;
        send this, eGo, v;
        receive { case eGo: (p: int) { r = 3; } }
        return r;
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant nonneg: forall (a: M) :: a.n >= 0; }
Proof { prove T; }
`, "return r;", "return r - 5;"},
	{"&& runs a right side that waits only when the left holds", `
event eGo;
machine M {
    var c: int;
    var ok: bool;
    start state A {
        entry { ok = c > 100 && mark(); }
    }
    fun mark(): bool {
        c = 5;
        send this, eGo;
        receive { case eGo: { } }
        return true;
    }
}
init-condition forall (a: M) :: a.c == 0;
Theorem T { invariant zero: forall (a: M) :: a.c == 0; }
Proof { prove T; }
`, "c > 100 &&", "c < 100 &&"},
	{"recursion that waits, inside an expression", `
event eGo;
machine M {
    var n: int;
    var c: int;
    start state A {
        entry { n = 1 + again(2); }
    }
    fun again(k: int): int {
        if (k <= 0) { return 0; }
        send this, eGo;
        receive { case eGo: { } }
        return 1 + again(k - 1);
    }
}
init-condition forall (a: M) :: a.c == 0;
Theorem T { invariant zero: forall (a: M) :: a.c == 0; }
Proof { prove T; }
`, "if (k <= 0) { return 0; }", "if (k <= 0) { c = 5; return 0; }"},
	{"recursion escaping into a handler whose recursion escapes too", `
event eR;
machine M {
    var n: int;
    var c: int;
    start state A {
        entry { f(2); }
        on eR do { g(2); }
    }
    state B {
        entry { }
    }
    fun f(k: int) {
        if (k <= 0) { raise eR; }
        f(k - 1);
        n = 0;
    }
    fun g(k: int) {
        if (k <= 0) { goto B; }
        g(k - 1);
        n = 1;
    }
}
init-condition forall (a: M) :: a.c == 0;
Theorem T { invariant zero: forall (a: M) :: a.c == 0; }
Proof { prove T; }
`, "state B {\n        entry { }", "state B {\n        entry { c = 5; }"},
	{"recursive pure function", `
pure reach(n: int): bool = n <= 0 || reach(n - 1);
event eGo;
machine M {
    var n: int;
    start state A {
        entry { n = 1; }
        on eGo do { n = n + 1; }
    }
}
init-condition forall (a: M) :: a.n == 1;
Theorem T { invariant pos: forall (a: M) :: a.n >= 1 && reach(2); }
Proof { prove T; }
`, "n <= 0 ||", "n <= 0 &&"},
	// a pure function with a body called from code: verify expands it where the handler runs, as check evaluates it
	{"pure with a body in code", `
type tSpa = (port: int, open: bool);
pure userSpa(): tSpa = (port = 22, open = false);
pure opens(s: tSpa, p: int): bool = s.open && s.port == p;
event eKnock: int;
machine M {
    var spa: tSpa;
    var opened: bool;
    start state A {
        entry { spa = userSpa(); send this, eKnock, 22; }
        on eKnock do (p: int) { spa = userSpa(); opened = opened || opens(spa, p); send this, eKnock, p; }
    }
}
init-condition forall (a: M) :: !a.opened;
Theorem T { invariant closed: forall (a: M) :: !a.opened; }
Proof { prove T; }
`, "open = false", "open = true"},
	// a machine-kind test in a handler: only the kind of the machine sent tells which branch runs
	{"is on a machine kind in code", `
event e: (from: machine);
machine B { start state S { ignore e; } }
machine A {
    var n: int;
    start state S {
        entry { send this, e, (from = this,); }
        on e do (p: (from: machine)) { if (p.from is A) { n = 1; } else { n = 2; } send this, e, (from = this,); }
    }
}
init-condition forall (a: A) :: a.n == 0;
Theorem T {
    invariant to_self: forall (q: e, a: A) :: sent q && q targets a ==> q.from == a;
    invariant never2: forall (a: A) :: a.n != 2;
}
Proof { prove T; }
`, "p.from is A", "p.from is B"},
	{"receive inside a recursive function", `
event eGo;
machine M {
    var n: int;
    var c: int;
    var d: int;
    start state A {
        entry { d = depth(3); c = 0; }
    }
    fun depth(k: int): int {
        var r: int;
        if (k <= 0) { return 0; }
        send this, eGo;
        receive { case eGo: { n = n + 1; } }
        r = depth(k - 1);
        return r + 1;
    }
}
init-condition forall (a: M) :: a.c == 0;
Theorem T { invariant zero: forall (a: M) :: a.c == 0; }
Proof { prove T; }
`, "c = 0;", "c = 5;"},
	{"goto inside a recursive function", `
machine M {
    var n: int;
    var c: int;
    start state A {
        entry { down(3); }
        exit { c = 0; }
    }
    state B {
        entry { }
    }
    fun down(k: int) {
        if (k <= 0) { goto B; }
        down(k - 1);
        n = n + 1;
    }
}
init-condition forall (a: M) :: a.c == 0;
Theorem T { invariant zero: forall (a: M) :: a.c == 0; }
Proof { prove T; }
`, "c = 0;", "c = 5;"},
	{"&& runs its right side only when the left holds", `
machine M {
    var n: int;
    start state A {
        entry { if (false && bump()) { } }
    }
    fun bump(): bool { n = n - 1; return true; }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant zero: forall (a: M) :: a.n == 0; }
Proof { prove T; }
`, "false && bump()", "true && bump()"},
	{"a loop's prints may call what changes variables", `
machine M {
    var n: int;
    var c: int;
    start state A {
        entry {
            var i: int;
            while (i < 3) { print format("{0}", step()); i = i + 1; }
        }
    }
    fun step(): int { n = n + 1; return n; }
}
init-condition forall (a: M) :: a.c == 0;
Theorem T { invariant zero: forall (a: M) :: a.c == 0; }
Proof { prove T; }
`, "n = n + 1;", "c = 5;"},
	{"what a print shows may fail", `
machine M {
    var n: int;
    start state A {
        entry { if (n != 0) { print format("{0}", 7 / n); } }
    }
}
Proof { prove default; }
`, "n != 0", "n != 1"},
	{"receive in a tail call's argument", `
event eGo;
machine M {
    var n: int;
    start state A {
        entry { again(3); }
    }
    fun again(k: int) {
        if (k > 0) { n = n + 1; again(ask(k) - 1); }
    }
    fun ask(k: int): int {
        send this, eGo;
        receive { case eGo: { } }
        return k;
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant nonneg: forall (a: M) :: a.n >= 0; }
Proof { prove T; }
`, "n = n + 1;", "n = n - 1;"},
	{"raise", `
event e;
event f: int;
machine M {
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { send this, e; raise f, 3; }
        on f do (n: int) { x = n; }
    }
}
init-condition forall (a: M) :: a.x == 0;
Theorem T {
    invariant three: forall (a: M) :: a.x == 0 || a.x == 3;
    invariant no_f: forall (l: f) :: !inflight l;
}
Proof { prove T; }
`, "raise f, 3;", "raise f, 4;"},
	// no machine is sent an event that is only announced: no rule has to say so
	{"announced only", `
event eDone: int; event eGo;
spec Count observes eDone { var n: int; start state S { on eDone do { n = n + 1; } } }
machine M {
    start state A { entry { announce eDone, 1; send this, eGo; } on eGo goto B; }
    state B { ignore eGo; }
}
invariant atA: forall (e: eGo, m: M) :: inflight e && e targets m ==> m is A || m is B;
`, "announce eDone, 1;", "send this, eDone, 1;"},
	{"announced, and sent through a variable", `
event eDone; event eGo;
spec Count observes eDone { start state S { ignore eDone; } }
machine M {
    start state A { entry { Tell(eGo); announce eDone; } ignore eGo; }
    fun Tell(ev: event) { send this, ev; }
}
invariant announced: forall (e: eDone) :: !inflight e;
`, "Tell(eGo);", "Tell(eDone);"},
	{"announce", `
event e;
event seen: int;
spec S observes seen {
    start state A { on seen do (n: int) { assert n > 0; } }
}
machine M {
    start state A {
        entry { send this, e; }
        on e do { announce seen, 1; send this, e; }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`, "announce seen, 1;", "announce seen, 0;"},
	{"recursion going to another state inside a spec's handler", `
event e;
event seen: int;
spec S observes seen {
    start state A {
        on seen do (n: int) { f(n, true); }
        exit { }
    }
    state B {
        ignore seen;
    }
    var d: int;
    fun f(k: int, top: bool) {
        if (!top && k <= 0) { goto B; }
        f(k - 1, false);
        d = k;
    }
}
machine M {
    start state A {
        entry { send this, e; }
        on e do { announce seen, 1; send this, e; }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`, "exit { }", "exit { assert false; }"},
	{"a spec raising its own event", `
event seen: int;
spec S observes seen {
    var c: int;
    start state A { on seen do (n: int) { if (n > 0) { raise seen, n - 1; } } }
}
machine M {
    var b: bool;
    start state A { entry { announce seen, 1; } }
}
init-condition forall (a: M) :: !a.b;
Theorem T { invariant down: forall (a: M) :: !a.b; }
Proof { prove T; }
`, "entry { announce", "entry { b = true; announce"},
	{"a quantifier over the elements of a local set", `
event e: int;
machine M {
    var n: int;
    start state A {
        entry { send this, e, 1; }
        on e do (x: int) { var ls: set[int]; ls += (x); assume forall (y: int) :: y in ls ==> y < 3; n = x; }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant below: forall (a: M) :: a.n < 3; }
Proof { prove T; }
`, "y < 3", "y < 4"},
	{"a spec's goto runs the target's entry with its payload", `
event e;
event seen: int;
spec S observes seen {
    start state A {
        on seen do (n: int) { goto B, n; }
    }
    state B {
        entry (k: int) { assert k > 0; }
        on seen goto A;
    }
}
machine M {
    start state A {
        entry { send this, e; }
        on e do { announce seen, 1; send this, e; }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`, "announce seen, 1;", "announce seen, 0;"},
	{"a spec's entries going to each other's states", `
event e;
event seen;
spec S observes seen {
    var c: int;
    start state A {
        on seen do { c = 3; goto B; }
    }
    state B {
        entry { if (c > 0) { c = c - 1; goto C; } }
        on seen goto A;
    }
    state C {
        entry { goto B; }
        ignore seen;
    }
}
machine M {
    start state A {
        entry { send this, e; }
        on e do { announce seen; send this, e; }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`, "entry { goto B; }", "entry { assert false; goto B; }"}, {"a seq read in range", runtimeFailures, "sizeof(q) > 3)", "sizeof(q) > 2)"},
	{"a seq write in range", runtimeFailures, "sizeof(q) > 4)", "sizeof(q) > 3)"},
	{"a seq removal in range", runtimeFailures, "sizeof(q) > 5)", "sizeof(q) > 4)"},
	{"a seq insert in range", runtimeFailures, "sizeof(q) >= 2)", "sizeof(q) >= 1)"},
	{"a map read of a present key", runtimeFailures, "(3 in mp)", "(4 in mp)"},
	{"a map insert of a new key", runtimeFailures, "!(1 in mp)", "!(2 in mp)"},
	{"an index into keys in range", runtimeFailures, "sizeof(mp) > 2)", "sizeof(mp) > 1)"},
	{"choose from a nonempty set", runtimeFailures, "sizeof(s) != 0)", "sizeof(s) >= 0)"},
	{"an index into a set in range", runtimeFailures, "sizeof(s) > 1)", "sizeof(s) > 0)"},
	{"a send to a machine, not null", runtimeFailures, "(t != null)", "(true)"},
	{"a send of an event, not null", runtimeFailures, "ev = eGo;", "x = 0;"},
	// a spec sees a step's announce at once, but B may take eGo first once it is sent: check runs B in between
	{"announce after a send", `
event eGo; event eTick; event eDone; event eSeen;
pure b(): B;
init-condition b() is B;
machine A {
    start state S { entry { send this, eTick; announce eDone; send b(), eGo; goto Sent; } }
    state Sent { ignore eTick; }
}
machine B { start state S { on eGo do { announce eSeen; } } }
spec Order observes eDone, eSeen {
    var done: bool;
    start state W {
        on eDone do { done = true; }
        on eSeen do { assert done; }
    }
}
init-condition !Order.done;
Theorem T {
    invariant b_is_b: b() is B;
    invariant go_after_done: forall (e: eGo) :: sent e ==> Order.done;
}
Proof { prove T; }
`, "announce eDone; send b(), eGo;", "send b(), eGo; announce eDone;"},
	// an element chosen from a set[Proc] is a Proc or null itself: no other kind, no other reference of null's kind
	{"choose a machine", `
event eGo;
event eMsg: (p: Proc, q: Proc);
pure outs(p: Proc): set[Proc];
init-condition forall (p: Proc) :: !(default(Proc) in outs(p));
machine Proc {
    start state Start { entry { send this, eGo; goto Running; } }
    state Running {
        on eGo do {
            var q: Proc;
            if (sizeof(outs(this)) > 0) {
                q = choose(outs(this));
                send q, eMsg, (p = this, q = q);
            }
        }
        ignore eMsg;
    }
}
machine Other { start state S { } }
Lemma graph { invariant no_null: forall (p: Proc) :: !(default(Proc) in outs(p)); }
Theorem Routing {
    invariant go_to: forall (e: eGo, m: machine) :: sent e && e targets m ==> m is Proc;
    invariant msg_to: forall (e: eMsg, m: machine) :: sent e && e targets m ==> m is Proc;
}
Proof { prove graph; prove Routing using graph; }
`, "prove Routing using graph;", "prove Routing;"},
	// a foreach without invariants keeps the step's: each send to a neighbour keeps what the sent messages say
	{"foreach keeps invariants", `
event eMsg: (from: Node);
pure nbrs(i: Node): set[Node];
init-condition forall (i: Node, k: Node) :: !(default(Node) in nbrs(i)) && (k in nbrs(i)) == (i in nbrs(k));
machine Node {
    start state Start {
        entry {
            var k: Node;
            foreach (k in nbrs(this)) { send k, eMsg, (from = this,); }
            goto Done;
        }
    }
    state Done { ignore eMsg; }
}
Lemma graph {
    invariant no_null: forall (i: Node) :: !(default(Node) in nbrs(i));
    invariant symmetric: forall (i: Node, k: Node) :: (k in nbrs(i)) == (i in nbrs(k));
}
Theorem Routing {
    invariant msg_to: forall (e: eMsg, m: machine) :: sent e && e targets m ==> m is Node;
    invariant from_nbr: forall (e: eMsg, n: Node) :: sent e && e targets n ==> e.from in nbrs(n);
}
Proof { prove graph; prove Routing using graph; }
`, "(from = this,)", "(from = k,)"},
	// a Start entry's loop keeps the invariants as they read once the entry's goto leaves Start
	{"start entry loop", startEntryLoop, "reached = this == root();", "reached = false;"},
	// a spec's handler runs in its own frame, gotos too: the caller's i keeps its sort, and the two m aren't merged
	{"spec handler frame", specFrame, "k = m.k;", "k = -m.k;"},
}

const startEntryLoop = `
event eM: (from: Node);
pure root(): Node;
pure nbrs(n: Node): set[Node];
init-condition root() is Node && forall (n: Node) :: !(default(Node) in nbrs(n));
machine Node {
    var reached: bool;
    start state Start {
        entry {
            var k: Node;
            reached = this == root();
            if (this == root()) {
                foreach (k in nbrs(this)) { send k, eM, (from = this,); }
            }
            goto Running;
        }
    }
    state Running { on eM do { reached = true; } }
}
Lemma graph { invariant root_node: root() is Node && forall (n: Node) :: !(default(Node) in nbrs(n)); }
Lemma sending { invariant sent_reached: forall (e: eM) :: sent e ==> !(e.from is Start) && e.from.reached; }
Proof { prove graph, sending; }
`

const specFrame = `
event eSize: (n: int);
event eSet: (n: int, c: int);
event eGo: (k: int);
fun Ring(n: int) {
    var i: int;
    announce eSize, (n = n,);
    while (i < n) { i = i + 1; }
}
spec S observes eSize, eSet {
    var size: int;
    start state Init { on eSize do (m: (n: int)) { size = m.n; goto Two; } ignore eSet; }
    state Two { on eSet do (m: (n: int, c: int)) { size = m.c; goto Two; } ignore eSize; }
}
machine M {
    var k: int;
    start state A {
        entry { Ring(2); send this, eGo, (k = 1,); }
        on eGo do (m: (k: int)) { announce eSet, (n = 0, c = 1); k = m.k; }
    }
}
init-condition forall (x: M) :: x.k == 0;
Theorem T {
    invariant go: forall (e: eGo) :: sent e ==> e.k >= 0;
    invariant k: forall (x: M) :: x.k >= 0;
}
Proof { prove T; }
`

// sentFirst proves that B takes eOne before eTwo, which another machine sends it, but only when asked after eOne was sent.
const sentFirst = `
event eOne; event eTwo; event eAsk;
pure b(): B;
pure c(): C;
axiom b() != default(B) && c() != default(C);
machine A { start state S { entry { send b(), eOne; send c(), eAsk; } } }
machine C { start state S { on eAsk do { send b(), eTwo; } } }
machine B {
    var one: bool;
    start state S { on eOne do { one = true; } on eTwo do { assert one; } }
}
init-condition forall (x: B) :: !x.one;
Theorem T {
    invariant to_b: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo) ==> m == b();
    invariant to_c: forall (e: event, m: machine) :: inflight e && e targets m && e is eAsk ==> m == c();
    invariant asks: forall (y: eAsk) :: inflight y && !b().one ==> exists (e: eOne) :: e targets b() && e before y; // asks
    invariant first: forall (y: eTwo) :: inflight y && !b().one ==> exists (e: eOne) :: e targets b() && e before y;
}
Proof { prove T; prove default using T; }
`

// receivedFirst proves that of eOne and eTwo B's receive takes eOne.
const receivedFirst = `
event eOne; event eTwo;
pure b(): B;
axiom b() != default(B);
machine A { start state S { entry { send b(), eOne; send b(), eTwo; } } }
machine B {
    var one: bool;
    start state S { entry { receive { case eOne: { one = true; } case eTwo: { assert one; } } } defer eOne, eTwo; }
}
init-condition forall (x: B) :: !x.one;
Theorem T {
    invariant to_b: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo) ==> m == b();
    invariant first: forall (y: eTwo) :: inflight y && !b().one ==> exists (e: eOne) :: e targets b() && e before y;
}
Proof { prove T; prove default using T; }
`

// nullLast proves that the null event comes once the machine took what it sent itself.
const nullLast = `
event eOne;
machine M {
    var one: bool;
    start state S { entry { send this, eOne; } on eOne do { one = true; } on null do { assert one; goto T; } }
    state T { ignore eOne; }
}
init-condition forall (m: M) :: !m.one;
Theorem T { invariant first: forall (m: M) :: started m && m is S && !m.one ==> exists (e: eOne) :: e targets m && e before m; }
Proof { prove T; prove default using T; }
`

// loopedFirst proves that what a loop sends, and what follows it, comes after what was sent before it.
const loopedFirst = `
event eOne; event eTwo;
pure b(): B;
axiom b() != default(B);
machine A {
    var k: int;
    start state S {
        entry {
            send b(), eOne; /* first */
            assert exists (e: eOne) :: e targets b() && e before this;
            while (k < 3) { send b(), eTwo; k = k + 1; }
            while (k < 5) { k = k + 1; }
            while (k < 7) { new B(); k = k + 1; }
            send b(), eTwo;
            send b(), eOne;
        }
    }
}
machine B {
    var one: bool;
    start state S { on eOne do { one = true; } on eTwo do { assert one; } }
}
init-condition forall (x: B) :: !x.one;
Theorem T {
    invariant to_b: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo) ==> m == b();
    invariant first: forall (y: eTwo) :: inflight y && !b().one ==> exists (e: eOne) :: e targets b() && e before y;
}
Proof { prove T; prove default using T; }
`

// beforeLaws proves what holds of before in any program, here one that relays, waits, defers, raises, loops and halts.
const beforeLaws = `
event eOne: (n: int); event eTwo; event eAsk: (from: machine);
pure b(): B;
pure c(): C;
axiom b() != default(B) && c() != default(C);
machine A {
    var k: int;
    start state S {
        entry {
            send b(), eOne, (n = 1,);
            while (k < 3) { send c(), eAsk, (from = this,); k = k + 1; }
            receive { case eTwo: { send b(), eTwo; } }
            send b(), halt;
        }
        ignore eOne, eTwo, eAsk;
    }
}
machine C {
    start state S {
        defer eTwo;
        on eAsk do (q: (from: machine)) { send b(), eTwo; if (q.from != default(machine)) { send q.from, eTwo; } }
        on null goto T;
        on eOne do { new A(); }
    }
    state T { ignore eOne, eTwo, eAsk; entry { send b(), eOne, (n = 2,); } }
}
machine B {
    start state S {
        on eOne do { send c(), eTwo; }
        on eTwo do { raise eAsk, (from = this,); }
        on eAsk do (q: (from: machine)) { send c(), eOne, (n = 3,); }
    }
}
Theorem T {
    invariant self: forall (x: event) :: !(x before x);
    invariant through: forall (x: event, y: event, z: event) :: x before y && y before z ==> x before z;
    invariant heard: forall (x: event, y: event, m: machine) :: x before y && y before m ==> x before m;
}
Proof { prove T; }
`

// waitingTwice proves that its answers come only while they are waited for.
const waitingTwice = `
event eAsk: (m: M, n: int); event eOne; event eTwo;
pure server(): S;
axiom server() != default(S);
machine S { start state U { on eAsk do (r: (m: M, n: int)) { if (r.n == 1) { send r.m, eOne; } else { send r.m, eTwo; } } } }
machine M {
    start state A {
        entry {
            send server(), eAsk, (m = this, n = 1); receive { case eOne: { } }
            send server(), eAsk, (m = this, n = 2); receive { case eTwo: { } }
        }
    }
}
pure of(e: event, c: M): bool = e is eAsk && (e as eAsk).m == c || (e is eOne || e is eTwo) && e targets c;
Theorem T {
    invariant one: forall (e: eOne, c: M) :: inflight e && e targets c ==> waiting c for eOne;
    invariant two: forall (e: eTwo, c: M) :: inflight e && e targets c ==> waiting c for eTwo;
    invariant asks: forall (e: eAsk) :: inflight e ==> e.n == 1 && waiting e.m for eOne || e.n == 2 && waiting e.m for eTwo;
    invariant alone: forall (e: event, f: event, c: M) :: inflight e && inflight f && of(e, c) && of(f, c) ==> e == f;
    invariant to_s: forall (e: eAsk, m: machine) :: inflight e && e targets m ==> m is S;
    invariant to_m: forall (e: event, m: machine) :: inflight e && e targets m && (e is eOne || e is eTwo) ==> m is M;
}
Proof { prove T; prove default using T; }
`

// runtimeFailures guards each operation P fails a run on; each case's mutation loosens one guard.
const runtimeFailures = `
event eGo;
machine M {
    var q: seq[int];
    var mp: map[int, int];
    var s: set[int];
    var t: machine;
    var ev: event;
    var x: int;
    start state A {
        entry { send this, eGo; }
        on eGo do {
            if (sizeof(q) > 3) { x = q[3]; }
            if (sizeof(q) > 4) { q[4] = 1; }
            if (sizeof(q) > 5) { q -= (5); }
            if (sizeof(q) >= 2) { q += (2, 5); }
            if (3 in mp) { x = mp[3]; }
            if (!(1 in mp)) { mp += (1, 2); }
            if (sizeof(mp) > 2) { x = keys(mp)[2]; }
            if (sizeof(s) != 0) { x = choose(s); }
            if (sizeof(s) > 1) { x = s[1]; }
            if (t != null) { send t, eGo; }
            ev = eGo;
            send this, ev;
        }
    }
}
Theorem T { invariant trivial: forall (a: M) :: a == a; }
Proof { prove T; }
`

// TestVerifyLanguage: the encoding of each construct proves what holds and refutes what doesn't.
func TestVerifyLanguage(t *testing.T) {
	for _, c := range langCases {
		if !strings.Contains(c.src, c.old) {
			t.Fatalf("%s: no %q to mutate", c.name, c.old)
		}
		for _, mutated := range []bool{false, true} {
			name, src, timeout := c.name, c.src, 20*time.Second
			if mutated { // refuted by a trace, or the solver's timeout
				name, src, timeout = name+"/mutated", strings.Replace(src, c.old, c.new, 1), 3*time.Second
			}
			t.Run(name, func(t *testing.T) {
				t.Parallel()
				prog, err := parse(t, src)
				if err != nil {
					t.Fatal(err)
				}
				res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: timeout})
				if err != nil {
					t.Fatal(err)
				}
				if res.OK() == mutated {
					t.Errorf("verified %v, want %v: %v", res.OK(), !mutated, failures(res))
				}
			})
		}
	}
}
