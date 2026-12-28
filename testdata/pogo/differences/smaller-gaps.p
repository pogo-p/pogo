// What docs/differences/smaller-gaps.md lists: P's verifier or parser stops at each of these. pogo verifies them.
type tPos = (pos: int);
event eGo;

pure limit(): map[int, int];

machine M {
    var n: int;
    var s: seq[int];
    var m: map[int, map[int, int]];
    var name: string;
    var p: tPos;
    var can: set[int];
    var must: set[int];
    var next: map[int, machine];
    start state S {
        entry {
            s = default(seq[int]);
            m[1] = default(map[int, int]);
            m[1][2] = 3;
            name = "a";
            p = (pos=0);
            if (sizeof(can) > 0) { n = choose(can, must); }
            n = 0;
            Stay();
        }
        on eGo do { }
    }
    fun Stay() {
        if (n == 0) { return; }
        n = 0;
    }
}

init-condition forall (x: M) :: x.n == 0 && x.s == default(seq[int]) && x.name == "a" && x.p.pos == 0;
init-condition forall (x: M) :: x.next == default(map[int, machine]);

invariant zero: forall (x: M) :: x.n == 0 && x.p.pos == 0;
invariant empty: forall (x: M) :: x.s == default(seq[int]);
invariant same: forall (x: M) :: x.name == "a";
invariant low: forall (x: M) :: 1 in limit() && limit()[1] > 0 ==> x.n < limit()[1];
invariant noTarget: forall (e: eGo, x: M) :: 1 in x.next && e targets x.next[1] ==> false;

Proof P { prove zero, empty, same, low, noTarget; }
