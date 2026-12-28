package p_test

import (
	"context"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
	"github.com/pogo-p/pogo/internal/smt"
)

// TestIdenticalChecksRunOnce: two proof blocks proving the same quantified invariant encode the same checks, and
// verify sends each to the solver once; bound variables must print the same in both.
func TestIdenticalChecksRunOnce(t *testing.T) {
	prog, err := parse(t, `
event e;
machine M {
    var n: int;
    start state A {
        entry { send this, e; }
        on e do { n = n + 1; send this, e; }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant pos: forall (a: M) :: a.n >= 0; }
Proof One { prove T; }
Proof Two { prove T; }
`)
	if err != nil {
		t.Fatal(err)
	}
	obs, checks, err := p.Checks(prog)
	if err != nil {
		t.Fatal(err)
	}
	if obs == 0 || 2*checks != obs {
		t.Errorf("%d obligations went to %d checks, want %d", obs, checks, obs/2)
	}
}

// TestScriptsShared: a check put together from its query's shared commands, when solved, is its obligation's script
// printed whole, for nested unrolled loops too.
func TestScriptsShared(t *testing.T) {
	src, err := os.ReadFile("../../testdata/pogo/repros/nested-loops.p")
	if err != nil {
		t.Fatal(err)
	}
	prog, err := parse(t, string(src))
	if err != nil {
		t.Fatal(err)
	}
	whole, put, err := p.Scripts(prog, 2)
	if err != nil {
		t.Fatal(err)
	}
	if len(whole) < 50 {
		t.Fatalf("%d obligations, want the unrolled copies' too", len(whole))
	}
	for i := range whole {
		if !slices.Equal(whole[i], put[i]) {
			t.Fatalf("obligation %d: put together, %d commands differ from its %d printed whole", i, len(put[i]), len(whole[i]))
		}
	}
}

// TestUnchangedFieldsNotStored: a step stores back only the variables and state it changed; store(F, this, F[this])
// stalls cvc5 on frame steps.
func TestUnchangedFieldsNotStored(t *testing.T) {
	prog, err := parse(t, `
event e;
machine M {
    var n: int;
    var s: map[int, int];
    start state A {
        entry { send this, e; }
        on e do { n = n + 1; send this, e; }
    }
}
init-condition forall (a: M) :: a.n == 0;
Theorem T { invariant small: forall (a: M, k: int) :: 0 <= a.n && (k in a.s ==> a.s[k] < 9); }
Proof { prove T; }
`)
	if err != nil {
		t.Fatal(err)
	}
	whole, _, err := p.Scripts(prog, 0)
	if err != nil {
		t.Fatal(err)
	}
	stored := func(name string) bool {
		re := regexp.MustCompile(`\(store \|v\.\d+\.` + name + `\|`)
		for _, s := range whole {
			if slices.ContainsFunc(s, re.MatchString) {
				return true
			}
		}
		return false
	}
	if !stored(`M\.n`) {
		t.Error("M.n changed but isn't stored")
	}
	if stored(`M\.s`) || stored(`M`) {
		t.Error("M.s or M's state stored back unchanged")
	}
}

// TestSplitOnStoredKey: a goal over a map its step stores into is split on whether each variable indexing it is the
// stored key, at most as many cases as asked; a goal over a map no step stores into isn't.
func TestSplitOnStoredKey(t *testing.T) {
	prog, err := parse(t, `
type tI = (prev: int, plin: seq[int], lin: seq[int]);
event eAdd: (v: int, prev: int);
machine M {
    var seen: map[int, int];
    start state S {
        entry { send this, eAdd, (v = 1, prev = 0); }
        on eAdd do (m: (v: int, prev: int)) { }
    }
}
spec D observes eAdd {
    var dag: map[int, tI];
    start state W {
        on eAdd do (m: (v: int, prev: int)) {
            var plin: seq[int];
            var lin: seq[int];
            if (m.v == 0 || m.v in dag || !(m.prev in dag || m.prev == 0)) {
                return;
            }
            if (m.prev in dag) {
                plin = dag[m.prev].lin;
            }
            lin = plin;
            lin += (sizeof(lin), m.v);
            dag[m.v] = (prev = m.prev, plin = plin, lin = lin);
        }
    }
}
init-condition D.dag == default(map[int, tI]);
init-condition forall (a: M) :: a.seen == default(map[int, int]);
Lemma L {
    invariant closed: forall (x: int) :: x in D.dag ==> x != 0 && (D.dag[x].prev in D.dag || D.dag[x].prev == 0);
    invariant plin: forall (x: int) :: x in D.dag && D.dag[x].prev in D.dag ==> D.dag[D.dag[x].prev].lin == D.dag[x].plin;
    invariant pair: forall (x: int, y: int) :: x in D.dag && y in D.dag && D.dag[x].prev == y ==> y != 0;
    invariant other: forall (a: M, k: int) :: k in a.seen ==> a.seen[k] == 0;
}
Proof { prove L; }
`)
	if err != nil {
		t.Fatal(err)
	}
	step := "M.S entry: " // the send runs D's handler
	for _, c := range []struct {
		most  int
		what  string
		cases int
	}{{8, "plin", 2}, {8, "pair", 4}, {2, "pair", 2}, {1, "plin", 0}, {8, "other", 0}} {
		got, err := p.Splits(prog, c.most)
		if err != nil {
			t.Fatal(err)
		}
		var cases []string
		for k, cs := range got {
			if strings.HasPrefix(k, step) && strings.Contains(k, c.what) {
				cases = cs
			}
		}
		if len(cases) != c.cases {
			t.Errorf("%s split in at most %d: %d cases, want %d: %q (all: %q)", c.what, c.most, len(cases), c.cases, cases, slices.Collect(maps.Keys(got)))
			continue
		}
		if c.cases == 2 && (!strings.Contains(cases[0], "(=> (= ") || !strings.Contains(cases[1], "(=> (not (= ")) {
			t.Errorf("%s: want the cases x == key and x != key, got %q", c.what, cases)
		}
	}
}

// TestLeanerQueries: an attempt with fewer assumptions leaves out a command's premises, after the step or everywhere,
// and nothing else.
func TestLeanerQueries(t *testing.T) {
	prog, err := parse(t, `
event e;
machine M {
    var step: int;
    var x: int;
    start state A {
        entry { send this, e; }
        on e do { x = x + step; send this, e; }
    }
}
init-condition forall (m: M) :: m.x == 0 && m.step == 1;
Lemma steps { invariant one: forall (m: M) :: m.step == 1; }
Lemma grows { invariant positive: forall (m: M) :: 0 <= m.x; }
Proof { prove steps; prove grows using steps; }
`)
	if err != nil {
		t.Fatal(err)
	}
	sizes, err := p.Leaner(prog)
	if err != nil {
		t.Fatal(err)
	}
	if len(sizes) == 0 {
		t.Fatal("no query has premises to leave out")
	}
	for _, s := range sizes {
		if s[0]-s[1] != 1 || s[1]-s[2] != 1 {
			t.Errorf("%d commands, %d without the premise after the step, %d without it at all: want one fewer each", s[0], s[1], s[2])
		}
	}
}

// TestSharedFailure: that d isn't zero is too hard for cvc5 from cubes and follows at once from four. With one worker
// and no timeout, a check of the first command that waits for no other would never end.
func TestSharedFailure(t *testing.T) {
	prog, err := parse(t, `
event eGo;
machine M {
    var a: int; var b: int; var c: int; var e: int; var d: int; var n: int;
    start state S {
        entry { send this, eGo; }
        on eGo do { n = 7 / d; }
    }
}
init-condition forall (m: M) :: m.a == 0 && m.b == 0 && m.c == 0 && m.e == 0 && m.d == -4;
Theorem Hard { invariant cubes: forall (m: M) :: m.d == m.a * m.a * m.a + m.b * m.b * m.b + m.c * m.c * m.c - 4 - 9 * m.e; }
Theorem Easy { invariant four: forall (m: M) :: m.d == -4; }
Proof P { prove Hard; prove Easy; }
`)
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	for _, units := range []bool{false, true} {
		res, err := prog.Verify(ctx, p.VerifyOptions{Strategy: p.StrategyProof, Workers: 1, Deterministic: units})
		if err != nil {
			t.Fatalf("deterministic %v: %v", units, err)
		}
		if !res.OK() {
			t.Errorf("deterministic %v: not proved: %+v", units, res.Failures())
		}
	}
}

// TestKeptAgree: cvc5 proves every goal of the corrected tutorials that pogo takes as kept without asking it.
func TestKeptAgree(t *testing.T) {
	bin, _, err := smt.Find()
	if err != nil {
		t.Fatal(err)
	}
	dirs, err := filepath.Glob(filepath.Join(testdataRoot, "pogo/verify/*"))
	if err != nil || len(dirs) == 0 {
		t.Fatalf("no corrected tutorials: %v", err)
	}
	for _, dir := range dirs {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			t.Parallel()
			prog, err := pload.Load([]string{dir}, nil)
			if err != nil {
				t.Fatal(err)
			}
			scripts, weaker, checks, err := p.KeptScripts(prog)
			if err != nil {
				t.Fatal(err)
			}
			t.Logf("%d of %d checks kept, %d of them weaker than an assumption", len(scripts), checks, weaker)
			if len(scripts) == 0 || weaker == 0 {
				t.Error("none to compare")
			}
			for _, script := range scripts {
				s, err := smt.StartOnce(t.Context(), bin)
				if err != nil {
					t.Fatal(err)
				}
				if err := s.SetTimeout(20 * time.Second); err != nil {
					t.Fatal(err)
				}
				if err := s.Do(script...); err != nil {
					t.Fatal(err)
				}
				if r, err := s.Check(); err != nil || r != smt.Unsat {
					t.Errorf("cvc5 says %s, %v: %s", r, err, script[len(script)-1])
				}
				_ = s.Close()
			}
		})
	}
}
