package p_test

import (
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestValueSemantics: copies share collections until written, yet no holder ever sees another's writes.
func TestValueSemantics(t *testing.T) {
	prog, err := parse(t, `
type T = (s: seq[int], m: map[int, seq[int]]);
event eSeq: seq[int];
event eT: T;
event eGo: seq[int];
fun bump(x: seq[int]): seq[int] { x[0] = x[0] + 1; return x; }
spec Mon observes eSeq { start state S { on eSeq do (p: seq[int]) { p[0] = 100; } } }
machine Recv {
  var kept: seq[int];
  start state S {
    on eSeq do (p: seq[int]) { assert p[0] == 1, "payload changed after send"; kept = p; p[0] = 50; assert kept[0] == 1; }
    on eT do (t: T) { assert t.m[1][0] == 1 && sizeof(t.s) == 1, "nested payload changed"; t.m[1][0] = 9; }
    on eGo goto G with (p: seq[int]) { p[0] = 7; }
  }
  state G { entry (p: seq[int]) { assert p[0] == 1, "with's write seen by entry"; } }
}
machine Main {
  var v: seq[int];
  start state S {
    entry {
      var a: seq[int]; var b: seq[int]; var t: T; var u: T; var ss: seq[seq[int]]; var st: set[seq[int]];
      var mm: map[int, seq[int]]; var mm2: map[int, seq[int]]; var e: seq[int]; var r: machine; var x: seq[any];
      var mi: map[int, int]; var ks: seq[int];
      a += (0, 1);
      b = a; b[0] = 2; assert a[0] == 1 && b[0] == 2;
      a[0] = 3; assert b[0] == 2;
      t.s += (0, 1); t.m[1] = a;
      u = t; u.s += (0, 5); u.m[1][0] = 7;
      assert sizeof(t.s) == 1 && t.m[1][0] == 3 && a[0] == 3 && u.m[1][0] == 7;
      a[0] = 1; t.m[1] = a;
      assert bump(a)[0] == 2 && a[0] == 1;
      e = bump(a); e[0] = 9; assert a[0] == 1;
      ss += (0, a); ss += (1, a);
      foreach (e in ss) { e[0] = 8; ss += (sizeof(ss), e); }
      assert sizeof(ss) == 4 && ss[0][0] == 1 && ss[1][0] == 1 && ss[2][0] == 8;
      ss[0][0] = 6; assert ss[1][0] == 1 && a[0] == 1;
      st += (a); a[0] = 4; assert !(a in st);
      a[0] = 1; assert a in st;
      mm[1] = a; mm2 = mm; mm2[1] += (1, 3); assert sizeof(mm[1]) == 1;
      e = values(mm)[0]; e[0] = 5; assert mm[1][0] == 1;
      mi[1] = 1; mi[2] = 2; mi[3] = 3; ks = keys(mi); mi -= (1); mi[4] = 4;
      assert sizeof(ks) == 3 && ks[0] == 1 && ks[2] == 3 && sizeof(keys(mi)) == 3 && keys(mi)[0] == 2;
      ks += (3, 9); ks[0] = 7; assert keys(mi)[0] == 2 && keys(mi)[2] == 4 && sizeof(keys(mi)) == 3;
      e = choose(ss); e[0] = 42; assert !(42 in ss[0]) && !(42 in ss[1]);
      x += (0, 1); x[0] = x; assert sizeof(x[0] as seq[any]) == 1 && (x[0] as seq[any])[0] == 1;
      v = a;
      r = new Recv();
      send r, eSeq, a; a[0] = 2;
      send r, eT, t; t.m[1][0] = 2;
      send r, eGo, v; v[0] = 2;
      announce eSeq, v; assert v[0] == 2;
    }
  }
}
test tc [main=Main]: assert Mon in { Main, Recv };
`)
	if err != nil {
		t.Fatal(err)
	}
	for tc, err := range prog.Checks() {
		if err != nil {
			t.Fatal(err)
		}
		if r := prog.Check(t.Context(), tc, p.Options{Schedules: 200, Workers: 4}); r.Bug != nil {
			t.Fatal(r.Bug.Msg)
		}
	}
}
