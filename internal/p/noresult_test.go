package p_test

import (
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

// TestVerifyNoResult: what a function without a result gives is null, wherever it is used.
func TestVerifyNoResult(t *testing.T) {
	uses := func(body string) string {
		return `event eGo;
fun ext();
machine M {
  var n: int;
  start state S { entry { ` + body + `
  } ignore eGo; }
  fun f() { }
  fun two() { n = 2; }
  fun waits() { receive { case eGo: { } } }
  fun again(k: int) { if (k > 0) { again(k - 1); } }
}
Proof { prove default; }
`
	}
	for name, body := range map[string]string{
		"compared":                       "assert f() == null;",
		"compared with itself":           "assert f() == f();",
		"in a condition":                 "if (f() != null) { assert false; }",
		"in a tuple":                     "assert (f(), 1) == (null, 1);",
		"in a set":                       "var s: set[any]; s += (f()); assert null in s;",
		"in a seq":                       "var s: seq[any]; s += (0, f()); assert s[0] == null;",
		"in a map":                       "var m: map[int, any]; m[1] = f(); assert m[1] == null;",
		"assigned":                       "var x: any; x = f(); assert x == null;",
		"returned":                       "return f();",
		"of one that changes something":  "assert two() == null; assert n == 2;",
		"of one in another language":     "assert ext() == null;",
		"of recursion":                   "assert again(2) == null; assert again(20) == null;",
		"of one that receives":           "n = 1; if (waits() == null) { n = 2; } assert n == 2;",
		"of one that receives, returned": "return waits();",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			res, err := program(t, uses(body)).Verify(t.Context(), p.VerifyOptions{Workers: 2, Timeout: 5 * time.Second})
			if err != nil {
				t.Fatal(err)
			}
			if !res.OK() {
				t.Errorf("not proved: %+v", res.Results)
			}
		})
	}
	t.Run("not null", func(t *testing.T) {
		t.Parallel()
		solves(t, uses("assert f() != null; // fails"))
	})
}
