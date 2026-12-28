package p_test

import (
	"path/filepath"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// TestEncodingGrowsLinearly: unrolling steps whose conditions call pure functions (let-bound parameters, a
// quantifier) must name each step's terms, so the query grows linearly with depth; inlining them copies every
// earlier step into the next, which doubled the query per step and ran out of memory.
func TestEncodingGrowsLinearly(t *testing.T) {
	prog, err := parse(t, `
event eStep;
pure n(): int;
pure inside(b: int): bool = 1 <= b && b <= n();
pure some(b: int): bool = exists (k: int) :: 0 <= k && k < b && k + k == b;
machine Walk {
    var at: int;
    var dir: int;
    start state Run {
        entry { send this, eStep; }
        on eStep do {
            if (inside(at + dir) && !some(at)) {
                at = at + dir;
            } else if (choose(2) == 0) {
                dir = 0 - dir;
            } else {
                at = at - dir;
            }
            send this, eStep;
        }
    }
}
init-condition forall (w: Walk) :: inside(w.at);
Theorem T { invariant stays: forall (w: Walk) :: inside(w.at); }
Proof P { prove T; }
`)
	if err != nil {
		t.Fatal(err)
	}
	checkGrowth(t, prog)
}

// checkGrowth fails if unrolling prog grows the query more than linearly in the steps: past 2d times one step's size
// at depth d. One unrolling gives every depth's size; the size guard stops a blow-up before it exhausts memory.
func checkGrowth(t *testing.T, prog *p.Program) {
	t.Helper()
	sizes, err := p.UnrollSizes(prog, 8)
	if err != nil {
		t.Fatal(err)
	}
	for d := 2; d < len(sizes) && sizes[1] > 0; d++ {
		if sizes[d] > 2*d*sizes[1] {
			t.Fatalf("query size %d at 1 step, %d at %d: more than linear", sizes[1], sizes[d], d)
		}
	}
}

// TestEncodingGrowsLinearlyEverywhere: checkGrowth on every tutorial and TLA+ translation.
func TestEncodingGrowsLinearlyEverywhere(t *testing.T) {
	for _, tu := range tutorials {
		t.Run(tu.dir, func(t *testing.T) {
			t.Parallel()
			checkGrowth(t, loadTutorial(t, tu.dir, tu.include))
		})
	}
	needTestcases(t)
	files, err := filepath.Glob(filepath.Join(testcasesRoot, "tlaplus", "specifications", "*", "*.p"))
	if err != nil || len(files) == 0 {
		t.Fatal("no TLA+ translations", err)
	}
	for _, f := range files {
		t.Run(filepath.Base(f), func(t *testing.T) {
			t.Parallel()
			prog, err := pload.Load([]string{f}, nil)
			if err != nil {
				t.Fatal(err)
			}
			checkGrowth(t, prog)
		})
	}
}
