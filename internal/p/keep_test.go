package p_test

import (
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// keepProg is a step whose loop, of no invariants of its own, runs n times; BODY and AFTER fill it in.
const keepProg = `
event e;
machine M {
    var a: int; var b: int; var n: int;
    start state S {
        entry { send this, e; }
        on e do {
            var i: int;
            while (i < n) { BODY i = i + 1; }
            AFTER
            send this, e;
        }
    }
}
init-condition forall (m: M) :: m.a == 0 && m.b == 0;
Theorem T {
    invariant A: forall (m: M) :: m.a >= 0;
    invariant B: forall (m: M) :: m.b >= 0;
}
Proof P { prove T; }
`

// TestKeepPerInvariant: a loop keeps the invariants an iteration keeps, and drops only the others; one kept only given
// a dropped one is dropped too.
func TestKeepPerInvariant(t *testing.T) {
	for _, tc := range []struct {
		name, body, after string
		proved            []string
		unkept            string // the invariant an unproved obligation says the loop didn't keep
	}{
		// B broken inside, restored after: A still kept (all-or-nothing keeping lost it)
		{"one kept", "a = a + 1; b = b - 1;", "b = 0;", []string{"T_A", "T_B"}, ""},
		{"one not kept", "a = a + 1; b = b - 1;", "", []string{"T_A"}, "T_B"},
		// A is kept only while b >= 0, which the loop breaks: neither is kept
		{"kept only given one not kept", "a = a + b; b = b - 1;", "b = 0;", []string{"T_B"}, "T_A"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			src := strings.NewReplacer("BODY", tc.body, "AFTER", tc.after).Replace(keepProg)
			prog, err := parse(t, src)
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 2, Timeout: 10 * time.Second,
				KeepTimeout: 2 * time.Second, Unroll: 1})
			if err != nil {
				t.Fatal(err)
			}
			pr := res.Results[0]
			if !slices.Equal(pr.Proved, tc.proved) {
				t.Errorf("proved %v, want %v; failures %+v", pr.Proved, tc.proved, res.Failures())
			}
			var unkept []p.Unkept
			for _, ob := range pr.Obligations {
				if ob.Verdict != p.Proved {
					unkept = append(unkept, ob.Unkept...)
				}
			}
			switch {
			case tc.unkept == "" && len(unkept) > 0:
				t.Errorf("unkept %+v, want none", unkept)
			case tc.unkept != "" && !slices.ContainsFunc(unkept, func(u p.Unkept) bool {
				return u.Invariant == tc.unkept && u.Verdict != p.Proved && u.Loop.Line == 9 // cvc5: unknown, quantified
			}):
				t.Errorf("unkept %+v, want %s at the loop", unkept, tc.unkept)
			}
		})
	}
}

// TestShortLoops: a loop that runs at most once is encoded no further, which proves nested ones the solver gives up on
// in full; one that may run again is not taken for short, nor one that is short only by an invariant no loop keeps.
func TestShortLoops(t *testing.T) {
	const nested = `
event e;
machine M {
    var n: int; var o: int; var s: set[int]; var m: map[int, int]; var q: seq[int];
    start state S {
        entry { send this, e; }
        on e do {
            var x: int; var y: int; var u: int;
            if (n > 0) { return; }
            n = 1;
            q += (0, 0);
            foreach (x in q) {
                foreach (y in s) { u = u + y; m[sizeof(m)] = u; }
                q += (0, 0);
            }
            if (u in m) { o = m[u]; }
        }
    }
}
init-condition forall (a: M) :: a.n == 0 && a.o == 0 && a.s == default(set[int]) && a.m == default(map[int, int]) && a.q == default(seq[int]);
Theorem T {
    invariant once: forall (a: M) :: a.n == 0 || a.n == 1;
    invariant fresh: forall (a: M) :: a.n == 0 ==> a.s == default(set[int]) && a.m == default(map[int, int]) && a.q == default(seq[int]);
    invariant zero: forall (a: M) :: a.o == 0;
}
Proof P { prove T; }
`
	kept := func(body, after string) string {
		return strings.NewReplacer("BODY", body, "AFTER", after, "m.a >= 0", "m.a == 0", "m.b >= 0", "m.b == 0").Replace(keepProg)
	}
	for _, tc := range []struct {
		name, src string
		proved    []string
	}{
		{"nested over an empty set", nested, []string{"T_once", "T_fresh", "T_zero"}},
		{"runs twice", kept("", "i = 0; while (i < 2) { a = a + 1; i = i + 1; } if (a == 1) { a = 0; }"), []string{"T_B"}},
		{"short only by an invariant not kept", kept("b = b + 1;", "i = 0; while (i < b) { a = a + 1; i = i + 1; } b = 0;"), []string{"T_B"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			prog, err := parse(t, tc.src)
			if err != nil {
				t.Fatal(err)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 2, Timeout: 5 * time.Second,
				KeepTimeout: 2 * time.Second, Unroll: 1})
			if err != nil {
				t.Fatal(err)
			}
			if got := res.Results[0].Proved; !slices.Equal(got, tc.proved) {
				t.Errorf("proved %v, want %v; failures %+v", got, tc.proved, res.Failures())
			}
		})
	}
}
