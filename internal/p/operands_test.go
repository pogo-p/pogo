package p_test

import (
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestOperandsKept: an operand keeps the value it had when a later one's function changes the variable it came from, and
// what an insert or an assignment changes is the variable as that function left it.
func TestOperandsKept(t *testing.T) {
	const program = `pure same(s: set[int]): set[int] = s;
pure size(s: set[int], n: int): int = sizeof(s) + n;
machine Main {
  var s: set[int]; var q: seq[int]; var m: map[int, int]; var qs: seq[seq[int]]; var t: set[int];
  fun add(): set[int] { s += (sizeof(s)); return s; }
  fun one(): int { s += (100); return 1; }
  fun push(): int { q += (0, 9); return 0; }
  fun reset(): int { q = default(seq[int]); m = default(map[int, int]); return 7; }
  fun of(s: set[int]): map[set[int], int] { var m: map[set[int], int]; m[s] = 0; return m; }
  start state S { entry { s += (5); q += (0, 1); m[5] = 5; qs += (0, q); BODY } }
}`
	for _, body := range []string{
		`assert s != add();`,
		`assert !(5 in s && s == add());`,
		`assert !(s in keys(of(add())));`,
		`assert q[push()] == 1; assert q[0] == 9;`,
		`t += (5); assert format("{0} {1}", s, one()) == format("{0} 1", t);`,
		`assert size(s, one()) == 2;`,
		`assert choose(s, add()) == 5;`,
		`q += (0, reset()); assert q[0] == 7 && sizeof(q) == 1;`,
		`m[reset()] = 2; assert sizeof(m) == 1 && m[7] == 2;`,
		`q[push()] = 3; assert q[0] == 3 && q[1] == 1;`,
		`qs[0][push()] = 3; assert qs[0][0] == 3 && q[1] == 1;`,
		`t = same(s); t += (6); assert sizeof(s) == 1;`,
		`t = same(s); s += (6); assert sizeof(t) == 1;`,
	} {
		t.Run(body, func(t *testing.T) {
			prog, err := parse(t, strings.Replace(program, "BODY", body, 1))
			if err != nil {
				t.Fatal(err)
			}
			for _, o := range []p.Options{{Schedules: 3}, {Exhaustive: true}, {Exhaustive: true, NoReduce: true}} {
				if r := prog.Check(t.Context(), prog.DefaultTest(), o); r.Bug != nil || r.Schedules == 0 {
					t.Errorf("exhaustive %t: %+v", o.Exhaustive, r.Bug)
				}
			}
		})
	}
}

// TestReceiveScope: a variable of a receive case is its own, whatever its name.
func TestReceiveScope(t *testing.T) {
	const program = `event eA: int; event eB; event eNo;
machine Main { start state S { entry { var x: int; var i: int; BODY } } }`
	for _, body := range []string{
		`x = 5; send this, eB; receive { case eB: { var x: bool; x = true; } } assert x == 5;`,
		`x = 5; send this, eA, 7; receive { case eA: (x: int) { assert x == 7; x = 8; } } assert x == 5;`,
		`x = 5; send this, eA, 7; receive { case eA: (y: int) { var i: int; i = y; x = i; } } assert x == 7 && i == 0;`,
		`x = 5; while (i < 3) { send this, eA, i; receive { case eA: (x: int) { i = i + 1; assert x == i - 1; } } } assert x == 5;`,
		`x = 5; send this, eA, 7; send this, eB; receive { case eA: (x: int) { receive { case eB: { var x: int; x = 1; } } assert x == 7; } }
		assert x == 5;`,
		`x = choose(2); i = x; send this, eB; receive { case eB: { assert x == i; } case eNo: { } case eA: (x: int) { } }`,
	} {
		t.Run(body, func(t *testing.T) {
			prog, err := parse(t, strings.Replace(program, "BODY", body, 1))
			if err != nil {
				t.Fatal(err)
			}
			for _, o := range []p.Options{{Schedules: 5}, {Exhaustive: true}, {Exhaustive: true, NoReduce: true}} {
				if r := prog.Check(t.Context(), prog.DefaultTest(), o); r.Bug != nil || r.Schedules == 0 {
					t.Errorf("exhaustive %t: %+v", o.Exhaustive, r.Bug)
				}
			}
		})
	}
}
