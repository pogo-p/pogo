package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomStarts     = flag.Int("random-starts", 25, "programs TestRandomSpecStarts makes")
	randomStartsFrom = flag.Uint64("random-starts-from", 1, "the seed of the first")
)

// startProgram ends at END, before which only its specs' start entries run code that changes something.
const startProgram = `event eEnd; event eR: int;
spec First observes eEnd {
  var a: int; var b: int; var q: seq[int]; var s: set[int];
  start state S { entry { var i: int; ONE } exit { b = b + 1; } on eR do (n: int) { var i: int; a = a + n; TWO } on eEnd do { END } }
  state T { entry (n: int) { var i: int; a = a + n; THREE } on eEnd do { END } }
  state U { entry { b = b * 2; } on eEnd do { END } }
  fun up(d: int) { if (d > 0) { up(d - 1); a = a + d; } }
  fun next(): int { b = b + 1; return b; }
}
spec Second observes eEnd { var c: int; start state S { entry { c = c + 1; goto V; } ignore eEnd; } state V { entry { c = c * 3; } ignore eEnd; } }
machine M { start state S { entry { announce eEnd; } ignore eEnd, eR; } }
init-condition First.a == 0 && First.b == 0 && First.q == default(seq[int]) && First.s == default(set[int]) && Second.c == 0;
invariant claim: CLAIM;
Proof { prove claim; prove default using claim; }
test tc [main=M]: assert First, Second in { M };
`

type startGen struct{ picker }

func (g startGen) steps(last string) string {
	var out strings.Builder
	for range g.IntN(4) {
		out.WriteString(g.one("a = a + 1;", "b = next();", "a = a * 2 - b;", "q += (0, next());", "s += (a);", "s -= (a);", "up(3);", "a = a + sizeof(q);",
			"i = 0; while (i < 3) { i = i + 1; a = a + i; }", "i = 0; while (i < 12) { i = i + 1; b = next(); }", "foreach (i in q) { a = a + i; }",
			"if (a > b) { a = a - b; } else { b = b - a; }", "assert a == a;", "if (a in s) { b = 7; }", "a = q[0];", "assert b < 9;") + " ")
	}
	return out.String() + last
}

// TestRandomSpecStarts: verify doesn't prove that the specs' start entries can't leave what they leave, nor that one that fails
// is right; and it proves what most leave.
func TestRandomSpecStarts(t *testing.T) {
	t.Parallel()
	failed, ended, proved := 0, 0, 0
	for i := range *randomStarts {
		seed := *randomStartsFrom + uint64(i)                 //nolint:gosec // a count
		g := startGen{picker{rand.New(rand.NewPCG(seed, 0))}} //nolint:gosec // reproducible
		src := strings.NewReplacer(
			"ONE", g.steps(g.one("", "goto T, a + 1;", "raise eR, 5;", "if (a > 1) { goto U; }")),
			"TWO", g.steps(g.one("", "goto T, b;", "goto U;")),
			"THREE", g.steps(g.one("", "goto U;", "if (b > 2) { goto U; } a = 9;"))).Replace(startProgram)
		verify := func(end, claim string) (*p.VerifyResult, *p.Program) {
			t.Helper()
			prog, err := parse(t, strings.NewReplacer("END", end, "CLAIM", claim).Replace(src))
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, src)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 100 * time.Millisecond, Unroll: 4})
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, src)
			}
			return res, prog
		}
		res, prog := verify(`assert false, format("ends {0} {1} {2} {3}", a, b, sizeof(q), sizeof(s));`, "true")
		r := prog.Check(t.Context(), prog.Test("tc"), p.Options{Schedules: 1, MaxSteps: 1000, Workers: 1})
		if r.Bug == nil {
			t.Fatalf("seed %d: no end\n%s", seed, src)
		}
		_, got, ok := strings.Cut(r.Bug.Msg, "ends ")
		if !ok {
			failed++
			if !strings.Contains(fmt.Sprint(failures(res)), "initial states: ") {
				t.Errorf("seed %d: nothing fails in the initial states, but %s\n%s", seed, r.Bug.Msg, src)
			}
			continue
		}
		ended++
		v := strings.Fields(got)
		is := fmt.Sprintf("First.a == %s && First.b == %s && sizeof(First.q) == %s && sizeof(First.s) == %s && Second.c == 3", v[0], v[1], v[2], v[3])
		if res, _ := verify("", "!("+is+")"); res.OK() {
			t.Errorf("seed %d: proved that they don't leave %s\n%s", seed, is, src)
		}
		if res, _ := verify("", is); res.OK() {
			proved++
		}
	}
	t.Logf("%d fail, %d end, %d of them proved", failed, ended, proved)
	if failed == 0 || proved*2 < ended {
		t.Errorf("%d programs fail; of %d that end, only %d are proved", failed, ended, proved)
	}
}
