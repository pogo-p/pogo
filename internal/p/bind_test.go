package p_test

import (
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// TestBindMachineName: `X -> M` makes M an interface X fills, so an X conforms to M wherever M is a type.
func TestBindMachineName(t *testing.T) {
	prog, err := parse(t, `event eHi;
machine Main { start state S { entry { var a: M; var b: M; a = new M(); b = a as M; b = a to M; send b, eHi; } } }
machine M receives eHi; { start state S { on eHi do {} } }
machine X receives eHi; { start state S { on eHi do { assert false, "X got it"; } } }
test T [main = Main]: { Main, X -> M };`)
	if err != nil {
		t.Fatal(err)
	}
	r := prog.Check(t.Context(), prog.Test("T"), p.Options{Schedules: 20})
	if r.Bug == nil || !strings.Contains(r.Bug.Msg, "X got it") {
		t.Fatalf("want X's assert, got %v", r.Bug)
	}
}

// TestBindRules: P's bind checks, the bound machine handles every event of the interface and takes its payload.
func TestBindRules(t *testing.T) {
	for _, c := range []struct{ x, want string }{
		{"machine X receives eA; { start state S { } }", "receive set of I is not a subset"},
		{"machine X receives eA, eB; { start state S { entry (n: string) {} } }", "payload type of I is not a subtype"},
	} {
		_, err := parse(t, `event eA; event eB;
interface I(int) receives eA, eB;
machine Main { start state S { entry { new I(1); } } }
`+c.x+`
test T [main = Main]: { Main, X -> I };`)
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: err %v", c.x, err)
		}
	}
}
