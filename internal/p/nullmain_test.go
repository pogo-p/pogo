package p_test

import (
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestVerifyNullMain: a test starts its main with null, which fails where the start entry takes what null isn't, as check says.
func TestVerifyNullMain(t *testing.T) {
	t.Parallel()
	for _, c := range []struct {
		name, entry string
		ok          bool
	}{
		{"int", "entry (k: int) { assert k < 5 || k >= 5; }", false},
		{"bool", "entry (b: bool) { assert b || !b; }", false},
		{"tuple", "entry (c: (n: int, b: bool)) { assert c.n < 5 || c.n >= 5; }", false},
		{"seq", "entry (s: seq[int]) { assert sizeof(s) >= 0; }", false},
		{"machine", "entry (m: machine) { assert m == null || m != null; }", true},
		{"kind", "entry (m: Main) { assert m == m; }", true},
		{"event", "entry (e: event) { assert e == e; }", true},
		{"any", "entry (x: any) { assert x == x; }", true},
		{"nothing", "entry { assert this == this; }", true},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			prog := program(t, "machine Main { start state S { "+c.entry+" } }\ntest run [main=Main]: { Main };\nProof { prove default; }")
			if r := prog.Check(t.Context(), prog.Tests[0], p.Options{Exhaustive: true, Workers: 1, MaxSteps: 50}); (r.Bug == nil) != c.ok {
				t.Errorf("check: %+v", r.Bug)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 1, Depth: 2, SearchTimeout: searchTime, Explore: 100})
			if err != nil {
				t.Fatal(err)
			}
			if fs := res.Failures(); res.OK() != c.ok || res.Exhausted || !c.ok && (len(fs) != 1 || !strings.HasPrefix(fs[0].What, "Main can start with null")) {
				t.Errorf("verified %v, model-checked %v: %+v", res.OK(), res.Exhausted, fs)
			}
		})
	}
}
