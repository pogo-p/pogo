package p

import (
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/smt"
)

// TestVerifyCores: the unsat cores show a lemma the proof never used (U's same_y), not one it did (L's no_never), and
// the handler that the premises keep from running.
func TestVerifyCores(t *testing.T) {
	if _, _, err := smt.Find(); err != nil {
		t.Skip(err)
	}
	prog, err := Parse(Source{Name: "cores.p", Text: `
event e;
event never;
machine M {
    var x: int;
    var y: int;
    start state A {
        entry { send this, e; }
        on e do { x = x + 1; send this, e; }
        on never do { x = x - 1; }
    }
}
init-condition forall (m: M) :: m.x == 0 && m.y == 0;
Lemma L { invariant no_never: forall (n: never) :: !inflight n; }
Lemma U { invariant same_y: forall (m: M) :: m.y == 0; }
Theorem T { invariant nonneg: forall (m: M) :: m.x >= 0; }
Proof {
    prove L;
    prove U;
    prove T using L, U;
}
`})
	if err != nil {
		t.Fatal(err)
	}
	res, err := prog.Verify(t.Context(), VerifyOptions{Strategy: StrategyProof, Workers: 2, Timeout: 10 * time.Second, Cores: true})
	if err != nil {
		t.Fatal(err)
	}
	if !res.OK() {
		t.Fatalf("not verified: %+v", res.Failures())
	}
	unused := strings.Join(res.Unused, "\n")
	if !strings.Contains(unused, "premise U_same_y") || strings.Contains(unused, "premise L_no_never") {
		t.Errorf("unused %q: want U_same_y, not L_no_never", res.Unused)
	}
	if v := strings.Join(res.Vacuous, "\n"); !strings.Contains(v, "on never") {
		t.Errorf("never runs %q: want the handler of never", res.Vacuous)
	}
}
