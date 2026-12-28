package p

import (
	"strings"
	"testing"
	"time"
)

// TestClosedStep: a closed entry's step ends in the states its runs ended in, each field a literal, so the goals
// after it are proved from them, and one that an end breaks isn't.
func TestClosedStep(t *testing.T) {
	src := `
machine M {
    var n: int;
    var s: set[int];
    var picked: int;
    start state S {
        entry {
            var x: int;
            s = default(set[int]);
            s += (1); s += (2);
            n = 0;
            foreach (x in s) { n = n + x; }
            picked = choose(s);
            goto Done, n;
        }
    }
    state Done { entry (k: int) { } }
}
Theorem T { invariant ends: forall (m: M) :: m is Done ==> m.n == 3 && 2 in m.s && (m.picked == 1 || m.picked == 2); }
Proof { prove T; }
`
	for _, c := range []struct {
		old, new string
		ok       bool
	}{{"", "", true}, {"m.n == 3", "m.n == 4", false}, {"m.picked == 1 ||", "", false}} {
		prog, err := Parse(Source{Name: "t.p", Text: strings.Replace(src, c.old, c.new, 1)})
		if err != nil {
			t.Fatal(err)
		}
		o := VerifyOptions{Workers: 2, Timeout: 10 * time.Second, Strategy: StrategyProof}
		m := prog.MachineByID["M"]
		if p := prog.newVerifier(o).closedEntry(m, m.Start); p == nil || len(p.ends) != 2 {
			t.Fatalf("%q: not closed with 2 ends: %+v", c.new, p)
		}
		res, err := prog.Verify(t.Context(), o)
		if err != nil {
			t.Fatal(err)
		}
		if res.OK() != c.ok {
			t.Errorf("mutation %q → %q: verified %v", c.old, c.new, res.OK())
		}
	}
}

// TestClosedEntry: a closed entry's runs try every choose and every order of a foreach over a set or map, so an
// assert that one order passes and another breaks isn't proved; paths that meet merge, so the runs stay few.
func TestClosedEntry(t *testing.T) {
	for _, c := range []struct {
		name, vars, body string
		ends             int    // distinct ends, when closed
		why              string // why not, else ""
	}{
		{"foreach order", "", `var s: set[int]; var x: int; var first: int; var seen: bool;
			s += (1); s += (2);
			foreach (x in s) { if (!seen) { first = x; seen = true; } }
			assert first == 1;`, 0, "assertion failed"},
		{"map keys order", "", `var mp: map[int, int]; var k: int; var last: int;
			mp[1] = 1; mp[2] = 2;
			foreach (k in keys(mp)) { last = k; }
			assert last == 2;`, 0, "assertion failed"},
		{"choose", "", `var s: set[int]; var x: int;
			s += (1); s += (2);
			x = choose(s);
			assert x == 1;`, 0, "assertion failed"},
		{"order-free sum", "", `var s: set[int]; var x: int; var sum: int;
			s += (1); s += (2); s += (3);
			foreach (x in s) { sum = sum + x; }
			assert sum == 6;`, 1, ""},
		{"chosen field", "var n: int;", `var s: set[int];
			s += (1); s += (2);
			n = choose(s);
			goto Done;`, 2, ""},
		{"reach by choose", "", `var todo: set[int]; var seen: set[int]; var u: int;
			todo += (0);
			while (sizeof(todo) > 0) {
				u = choose(todo);
				todo -= (u);
				if (!(u in seen)) { seen += (u); if (u < 6) { todo += (u + 1); todo += (u + 2); } }
			}
			assert sizeof(seen) == 8;`, 1, ""},
		{"foreach variable read after", "var n: int;", `var s: set[int]; var x: int;
			s += (1); s += (2);
			foreach (x in s) { }
			n = x; goto Done;`, 2, ""},
		{"read after a break", "var n: int;", `var u: int; var c: int;
			while (true) { u = choose(3); if (u > 0) { break; } c = c + 1; if (c > 2) { break; } }
			n = u; goto Done;`, 3, ""},
		{"read after a continue", "var n: int;", `var i: int; var last: int;
			n = 0;
			while (i < 2) { i = i + 1; if (last == 1) { n = 5; } last = 0; if ($) { last = 1; continue; } }
			goto Done;`, 2, ""},
		{"written in an inner loop", "var n: int;", `var i: int; var s: set[int]; var x: int; var u: int;
			n = 0; s += (1); s += (2);
			while (i < 2) { i = i + 1; if (u == 2) { n = 7; } foreach (x in s) { u = x; } }
			goto Done;`, 2, ""},
		{"written in part", "var n: int;", `var q: seq[int]; var i: int;
			q += (0, choose(2)); q += (1, 0);
			while (i < 2) { q[1] = i; i = i + 1; }
			n = q[0]; goto Done;`, 2, ""},
		{"written on one path", "var n: int;", `var u: int; var i: int;
			u = choose(2);
			while (i < 2) { i = i + 1; if (i == 9) { u = 5; } }
			n = u; goto Done;`, 2, ""},
		{"an inner loop's, read after a break", "var n: int;", `var s: set[int]; var x: int; var u: int;
			s += (1); s += (2);
			while (true) { foreach (x in s) { u = x; } break; }
			n = u; goto Done;`, 2, ""},
		{"an inner loop's, read after a continue", "var n: int;", `var s: set[int]; var x: int; var u: int; var i: int;
			n = 0; s += (1); s += (2);
			while (i < 2) { i = i + 1; if (u == 2) { n = 7; } foreach (x in s) { u = x; } if (i > 0) { continue; } u = 0; }
			goto Done;`, 2, ""},
		{"written in part, never read", "var n: int;", `var q: seq[int]; var i: int;
			q += (0, 0);
			while (i < 2) { q[0] = i; i = i + 1; }
			n = i; goto Done;`, 1, ""},
		{"assume prunes", "", `var x: int;
			x = choose(3);
			assume x == 2;
			assert x == 2;`, 1, ""},
		{"only printed after a loop", "", `var i: int; var y: int; y = 5;
			while (i < 3) { i = i + 1; } print format("{0}", y);`, 1, ""},
		{"only copied in a loop", "var n: int;", `var i: int; var y: int; var z: int; y = 5;
			while (i < 3) { i = i + 1; z = y; } n = i; goto Done;`, 1, ""},
		{"only given to a function that ignores it", "var n: int;", `var i: int; var y: int; y = 5;
			while (i < 3) { i = i + 1; } n = first(i, y); goto Done;`, 1, ""},
		{"only in a failure's text", "", `var i: int; var y: int; y = 5;
			while (i < 3) { i = i + 1; } assert i == 2, format("y is {0}", y);`, 0, "y is 5"},
		{"calls in two indexes", "var n: int;", `var q: seq[seq[int]]; var r: seq[int]; n = 0; r += (0, 0); q += (0, r);
			q[digit(1)][digit(2)] = 7; assert n == 12; goto Done;`, 1, ""},
		{"reads a field first", "var n: int;", `assert n == 0;`, 0, "reads n before writing it"},
		{"sends", "", `send this, e;`, 0, "it sends"},
		{"loops forever", "", `while (true) { }`, 0, "come back to a state"},
		{"keys outside a foreach", "", `var mp: map[int, int]; mp[1] = 1; assert keys(mp)[0] == 1;`, 0, "order that is open"},
		{"overflow", "", `var x: int; x = 2147483647; x = x * x; x = x * x;`, 0, "overflows"},
		{"loop invariants", "", `var s: set[int]; var x: int; var n: int; s += (1);
			foreach (x in s) invariant n == 5; { n = n + 1; }`, 0, "loop has invariants"}} {
		t.Run(c.name, func(t *testing.T) {
			digit := ""
			if c.vars != "" {
				digit = "\nfun digit(d: int): int { n = n * 10 + d; return 0; }"
			}
			src := "event e;\nmachine M {\n" + c.vars + "\nstart state S { entry {\n" + c.body + "\n} }\nstate Done { }" + digit + "\n}\n" +
				"fun first(a: int, b: int): int { return a; }\n"
			prog, err := Parse(Source{Name: "t.p", Text: src})
			if err != nil {
				t.Fatal(err)
			}
			m := prog.MachineByID["M"]
			outs, runs, why := prog.closedEntry(m, m.Start)
			switch {
			case c.why != "" && !strings.Contains(why, c.why):
				t.Errorf("why %q, want %q", why, c.why)
			case c.why == "" && why != "":
				t.Errorf("not closed: %s", why)
			case c.why == "" && len(outs) != c.ends:
				t.Errorf("%d ends, want %d", len(outs), c.ends)
			}
			if runs > 700 {
				t.Errorf("%d runs", runs)
			}
		})
	}
}
