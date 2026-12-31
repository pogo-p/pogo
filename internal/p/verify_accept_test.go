package p_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// pogo verify must accept every valid P program: run it to a verdict, never stop with "the verifier can't handle"
// or a solver error. A gap is a program it doesn't accept yet; each list below may only shrink, so a gap that closes
// fails its test until it is taken off.

// acceptTheorem makes verify encode every handler of a program that has no proofs of its own, and ask the solver
// about each: an invariant that holds but isn't the literal true.
const acceptTheorem = "Theorem PogoAccept { invariant pogo_accept: forall (m: machine) :: m == m; }\n" +
	"Proof { prove PogoAccept; }\n"

// acceptOptions run every stage pogo verify runs by default, the counterexample searches included, in small bounds.
var acceptOptions = p.VerifyOptions{Workers: 1, Timeout: 2 * time.Second, Machines: 1, Depth: 2, Messages: 1,
	SearchTimeout: 5 * time.Second, Explore: 1000}

// TestVerifyAcceptsRegressions: every valid program in P's regression suite, given a trivial invariant, verifies to
// a verdict. -short skips the ones that already do, as each runs the solver.
func TestVerifyAcceptsRegressions(t *testing.T) {
	extra := filepath.Join(t.TempDir(), "PogoAccept.p")
	if err := os.WriteFile(extra, []byte(acceptTheorem), 0o600); err != nil {
		t.Fatal(err)
	}
	var names []string
	for dir := range regressionDirs(t) {
		rel := strings.TrimPrefix(dir, regressionRoot+"/")
		names = append(names, rel)
		t.Run(rel, func(t *testing.T) {
			if _, known := regressionGaps[rel]; testing.Short() && !known {
				t.Skip("verifies")
			}
			t.Parallel()
			prog, err := pload.Load([]string{dir, extra}, nil)
			if err != nil {
				err = fmt.Errorf("load: %w", err)
			} else {
				_, err = prog.Verify(t.Context(), acceptOptions)
			}
			checkGap(t, regressionGaps, rel, err)
		})
	}
	staleGaps(t, regressionGaps, names)
}

// checkGap fails a program that isn't accepted unless it is a known gap, and a known gap that is now accepted.
func checkGap(t *testing.T, gaps map[string]string, name string, err error) {
	t.Helper()
	want, known := gaps[name]
	switch {
	case err == nil && known:
		t.Errorf("accepted now: take %s off the gaps (%s)", name, want)
	case err == nil:
	case !known:
		t.Errorf("not accepted: %v", err)
	case !strings.Contains(err.Error(), want):
		t.Errorf("stops at %q, the gap says %q", err, want)
	default:
		t.Logf("gap: %v", err)
	}
}

// staleGaps fails a gap naming no program, so a renamed or removed program leaves no dead entry.
func staleGaps(t *testing.T, gaps map[string]string, names []string) {
	t.Helper()
	for name := range gaps {
		if !slices.Contains(names, name) {
			t.Errorf("gap %s names no program", name)
		}
	}
}

// constructs are minimal valid programs, one per construct the verifier has stopped at; each gets acceptTheorem.
var constructs = []struct{ name, src string }{
	{"seq value", `machine M { var s: seq[int]; start state A { } }`},
	{"seq insert and index", `machine M { var s: seq[int]; var x: int;
		start state A { entry { s += (0, 1); x = s[0]; } } }`},
	{"seq assign into", `machine M { var s: seq[int]; start state A { entry { s += (0, 1); s[0] = 2; } } }`},
	{"seq remove", `machine M { var s: seq[int]; start state A { entry { s += (0, 1); s -= (0); } } }`},
	{"seq in", `machine M { var s: seq[int]; var b: bool; start state A { entry { b = 1 in s; } } }`},
	{"seq foreach", `machine M { var s: seq[int]; var t: int; var x: int;
		start state A { entry { foreach (x in s) { t = t + x; } } } }`},
	{"seq in a tuple", `type T = (a: seq[int], b: int); machine M { var t: T; start state A { } }`},
	{"seq keys", `machine M { var m: map[int, int]; var k: seq[int]; start state A { entry { k = keys(m); } } }`},
	{"sizeof", `machine M { var s: set[int]; var n: int; start state A { entry { n = sizeof(s); } } }`},
	{"float", `machine M { var x: float; start state A { entry { x = 1.5; x = x + 2.0; } } }`},
	{"any", `machine M { var a: any; start state A { entry { a = 1; } } }`},
	{"any cast", `machine M { var a: any; var x: int; start state A { entry { a = 1; x = a as int; } } }`},
	{"null", `machine M { var m: machine; var b: bool; start state A { entry { b = m == null; } } }`},
	{"enum to int", `enum E { E0, E1 } machine M { var x: int; start state A { entry { x = E1 to int; } } }`},
	{"new", `machine N { start state A { } } machine M { var n: machine; start state A { entry { n = new N(); } } }`},
	{"raise", `event e; machine M { start state A { entry { raise e; } on e goto B; } state B { } }`},
	{"announce", `event e; spec S observes e { start state X { on e goto X; } }
		machine M { start state A { entry { announce e; } } }`},
	{"receive", `event e; machine M { start state A { entry { send this, e; receive { case e: { } } } } }`},
	{"while", `machine M { var i: int; start state A { entry { while (i < 3) { i = i + 1; } } } }`},
	{"break", `machine M { var i: int; start state A { entry { while (true) { i = i + 1; if (i > 3) { break; } } } } }`},
	{"continue", `machine M { var i: int; start state A { entry { while (i < 3) { i = i + 1; continue; } } } }`},
	{"recursion", `machine M { var x: int; start state A { entry { x = f(3); } }
		fun f(n: int): int { if (n <= 0) { return 0; } return f(n - 1); } }`},
	{"loop over recursion that receives", `event e; machine M { var k: int;
		start state A { entry { var i: int; while (i < 9) { f(3); i = i + 1; } } ignore e; }
		fun f(n: int) { if ($) { receive { case e: { k = k + 1; } } } if (n > 0) { f(n - 1); print "x"; } } }`},
	{"tail recursion that receives a value", `event e: int; machine M { start state A { entry { f(); } ignore e; }
		fun f() { if ($) { receive { case e: (v: int) { } } } f(); } }`},
	{"return inside foreach", `machine M { var s: set[int]; var x: int; start state A { entry { x = f(); } }
		fun f(): int { var y: int; foreach (y in s) { return y; } return 0; } }`},
	{"goto inside foreach", `machine M { var s: set[int]; var y: int;
		start state A { entry { foreach (y in s) { goto B; } } } state B { } }`},
	{"event variable", `event e; machine M { var ev: event; start state A { entry { ev = e; send this, ev; } ignore e; } }`},
	{"call leaving the handler", `machine M { start state A { entry { f(); } } state B { } fun f() { goto B; } }`},
	{"map through a function", `machine M { var m: map[int, int]; start state A { entry { m = f(m); } }
		fun f(c: map[int, int]): map[int, int] { c[0] = 1; return c; } }`},
	{"set of sets", `machine M { var s: set[set[int]]; var e: set[int]; start state A { entry { s += (e); } } }
		init-condition forall (a: M, x: set[int], i: int) :: x in a.s && i in x ==> 0 <= i;`},
	{"map keyed by a set", `machine M { var m: map[set[int], int]; var e: set[int]; start state A { entry { m[e] = 1; } } }
		init-condition forall (a: M, x: set[int]) :: x in a.m ==> a.m[x] == 1;`},
}

// TestVerifyAcceptsConstructs: each construct's program, given a trivial invariant, verifies to a verdict.
func TestVerifyAcceptsConstructs(t *testing.T) {
	var names []string
	for _, c := range constructs {
		names = append(names, c.name)
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			prog, err := parse(t, c.src+"\n"+acceptTheorem)
			if err != nil {
				t.Fatalf("not valid P: %v", err)
			}
			_, err = prog.Verify(t.Context(), acceptOptions)
			checkGap(t, constructGaps, c.name, err)
		})
	}
	staleGaps(t, constructGaps, names)
}

// TestResumedCallChanges: a call that goes on from a receive in it may change only what verify counts on.
func TestResumedCallChanges(t *testing.T) {
	const src = `event eGo;
machine M {
  var n: int; var k: int;
  start state S { entry { k = asks(1); n = k; } ignore eGo; }
  fun asks(d: int): int { return waits(d) + 1; }
  fun waits(d: int): int { receive { case eGo: { %s } } return d; }
}
Proof { prove default; }
`
	for change, want := range map[string]string{"n = n + 1;": "verify missed that n changes here", "print \"no\";": "<nil>"} {
		prog, err := parse(t, fmt.Sprintf(src, change))
		if err != nil {
			t.Fatal(err)
		}
		if err := p.Unknowing(prog, "M", "waits"); !strings.Contains(fmt.Sprint(err), want) {
			t.Errorf("%s: stops with %v, want %q", change, err, want)
		}
	}
}
