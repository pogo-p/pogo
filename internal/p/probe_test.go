package p_test

import (
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// TestVerifyProbe: --probe names the fact an unproved obligation lacks: an init condition pinning a field for the
// initial states, a state its kind has left for a step; a run without Probe gives no hint.
func TestVerifyProbe(t *testing.T) {
	for _, c := range []struct{ name, src, at, hint string }{
		{"init", `
event eGo;
machine Car { start state S { ignore eGo; } }
machine Hall { var cars: set[Car]; var pos: map[Car, int]; start state S { ignore eGo; } }
Lemma l { invariant known: forall (h: Hall, c: Car) :: c in h.cars ==> c in h.pos; }
Proof P { prove l; }
`, "initial states", "proved when assuming init-condition forall (h: Hall) :: h.cars == default(set[Car]); add it if every run starts so"},
		{"state", `
event eInc;
event eGo;
machine Job { start state Start { on eGo goto Done; ignore eInc; } state Done { ignore eGo, eInc; } }
machine Boss { var j: Job; start state S { on eGo do { send j, eInc; } } }
Lemma l { invariant to_done: forall (e: eInc, m: Job) :: sent e && e targets m ==> m is Done; }
Proof P { prove l; }
`, "Boss.S on eGo", "proved when assuming invariant forall (j: Job) :: !(j is Start); add it (proved in turn)"},
	} {
		t.Run(c.name, func(t *testing.T) {
			prog, err := parse(t, c.src)
			if err != nil {
				t.Fatal(err)
			}
			o := p.VerifyOptions{Workers: 4, Timeout: 2 * time.Second, Strategy: p.StrategyProof}
			for _, probe := range []bool{false, true} {
				o.Probe = probe
				r, err := prog.Verify(t.Context(), o)
				if err != nil {
					t.Fatal(err)
				}
				var hints []string
				for _, f := range r.Failures() {
					if f.Step == c.at && strings.HasPrefix(f.What, "invariant") {
						hints = append(hints, f.Hint)
					}
				}
				switch {
				case len(hints) == 0:
					t.Fatalf("probe %v: no failure at %s: %+v", probe, c.at, r.Failures())
				case !probe && hints[0] != "":
					t.Errorf("hint without Probe: %s", hints[0])
				case probe && !strings.HasPrefix(hints[0], c.hint):
					t.Errorf("hint %q, want prefix %q", hints[0], c.hint)
				}
			}
		})
	}
}

// TestVerifyProbeKeys: a whole-map equality an invariant naming the keys present leaves unproved (LockHS's q == pc,
// before its invariant only) gets the fact that no other key is there, for both maps at once.
func TestVerifyProbeKeys(t *testing.T) {
	prog, err := parse(t, `
event eGo;
machine M {
    var a: map[int, int];
    var b: map[int, bool];
    start state S { entry { a[1] = 0; a[2] = 0; b[1] = true; goto R; } ignore eGo; }
    state R {
        on eGo do {
            var q: map[int, int]; var r: map[int, bool];
            q[1] = a[1]; q[2] = a[2]; r[1] = b[1];
            assert q == a && r == b;
        }
    }
}
Lemma l { invariant has: forall (m: M) :: m is R ==> 1 in m.a && 2 in m.a && 1 in m.b; }
Proof P { prove l; }
`)
	if err != nil {
		t.Fatal(err)
	}
	r, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 4, Timeout: 2 * time.Second, Strategy: p.StrategyProof, Probe: true})
	if err != nil {
		t.Fatal(err)
	}
	const want = "invariant forall (m: M, key: int) :: (key in m.a ==> key == 1 || key == 2) && (key in m.b ==> key == 1);"
	fs := r.Failures()
	if len(fs) == 0 || !strings.Contains(fs[0].Hint, want) {
		t.Errorf("failures %+v, want a hint naming %s", fs, want)
	}
}

// TestProbeCandidatesParse: every fact --probe tries states in P that parses and type-checks with the program, so no
// candidate is dropped silently; on translations with machine fields, collections and states of many kinds.
func TestProbeCandidatesParse(t *testing.T) {
	for _, f := range []string{"Elevator.p", "CRDT.p", "Nano.p", "LockHS.p"} { // LockHS: a spec's maps with keys named
		prog, err := pload.Load([]string{filepath.Join(testdataRoot, "pogo/tla", f)}, nil)
		if err != nil {
			t.Fatal(err)
		}
		for _, step := range []string{"initial states", "X.Y entry"} {
			if n, err := p.ProbeCandidates(prog, step); err != nil || n == 0 {
				t.Errorf("%s %s: %d candidates, %v", f, step, n, err)
			}
		}
	}
}
