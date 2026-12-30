package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomLoops     = flag.Int("random-loops", 15, "programs TestRandomLoops makes")
	randomLoopsFrom = flag.Uint64("random-loops-from", 1, "the seed of the first")
)

// loopProgram ends its entry at END. more ends every loop on it, as fuel only goes up.
const loopProgram = `event eX; event eY: int; event eZ: int; event eEnd;
machine W { start state S { entry (n: int) {} ignore eX, eY, eZ, eEnd; } }
spec Seen observes eZ, eEnd {
  var c: int;
  start state S { on eZ do (v: int) { c = c + v; } on eEnd do { SPECEND } }
}
machine M {
  var n: int; var k: int; var fuel: int; var three: set[int];
  start state S {
    entry {
      var x: int; var y: int; var z: int; var i: int; var j: int; var t: (int, int);
      var q: seq[int]; var s: set[int]; var m: map[int, int];
      n = 0; k = 0; fuel = 0;
      three += (1); three += (2); three += (3);
      q += (0, 5);
      LOOPS
      announce eEnd;
      END
    }
    ignore eX, eY, eZ, eEnd;
  }
  fun more(): bool { fuel = fuel + 1; n = n + 1; return fuel < 6; }
  fun bump(): bool { n = n + 1; return true; }
  fun count(): int { k = k + 1; return k; }
  fun zero(): int { k = k + 1; return 0; }
  fun self(): machine { n = n + 2; return this; }
  fun ev(): event { k = k + 3; return eX; }
  fun some(): set[int] { k = k + 1; return three; }
  fun plus(a: int): int { n = n + a; return a + 1; }
  fun again(d: int) { if (d > 0) { REPEATED again(d - 1); AFTER } }
}
Proof { prove default; }
test tc [main=M]: assert Seen in { M, W };
`

type loopGen struct{ picker }

// change is a statement that changes something, often by a call: in each place where P evaluates an expression.
func (g loopGen) change() string {
	return g.one("n = n + 1;", "k = k + 2;", "n = plus(n);", "bump();", "if (bump()) { k = k + 1; }", "if (!bump()) { } else { n = n + 1; }",
		"assume bump();", "assert bump();", `print format("{0}", count());`, "send self(), eX;", "send this, ev();", "send this, eY, count();",
		"announce eZ, count();", "announce eZ, 1;", "new W(count());", "if (3 in some()) { }", "if (sizeof(some()) == k) { n = n + 1; }")
}

// local is change, of the entry's locals too.
func (g loopGen) local() string {
	if g.IntN(2) == 0 {
		return g.change()
	}
	return g.one("x = x + 1;", "x = x + count();", "y = plus(x);", "t.0 = count();", "t = (count(), y);", "q[0] = count();", "q[zero()] = 2;",
		"m[count()] = 1;", "m[1] = count();", "s += (count());", "s -= (count());", "q += (zero(), 5);", "q += (0, count());", "q += (0, 5); q -= (zero());",
		"x = 7; if (true) { var x: int; }", "foreach (z in some()) { x = x + z; }", "x = count() as int;", "if (x > 4) { continue; }", "if (y > 5) { break; }")
}

func (g loopGen) loop(depth int) string {
	var body strings.Builder
	for range 1 + g.IntN(3) {
		if depth > 0 && g.IntN(5) == 0 {
			body.WriteString(g.loop(depth-1) + " ")
		} else {
			body.WriteString(g.local() + " ")
		}
	}
	count := []string{"j", "i"}[depth]
	return g.one(
		fmt.Sprintf("%s = 0; while (%[1]s < 4) { %[1]s = %[1]s + 1; %s}", count, &body),
		fmt.Sprintf("while (more()) { %s}", &body),
		fmt.Sprintf("foreach (%s in three) { %s}", count, &body),
		fmt.Sprintf("foreach (%s in three) invariant true; { %s}", count, &body),
		fmt.Sprintf("foreach (%s in q) { %s}", count, &body),
		"again(4);")
}

// TestRandomLoops: after loops and recursion that go on for longer than the proof follows them, verify doesn't prove
// that the program can't end as it does.
func TestRandomLoops(t *testing.T) {
	t.Parallel()
	ran := 0
	for i := range *randomLoops {
		seed := *randomLoopsFrom + uint64(i)                 //nolint:gosec // a count
		g := loopGen{picker{rand.New(rand.NewPCG(seed, 0))}} //nolint:gosec // reproducible
		src := strings.NewReplacer("LOOPS", g.loop(1), "REPEATED", g.change(), "AFTER", g.one("", g.change())).Replace(loopProgram)

		end, values := "END", "{0} {1} {2} {3} {4} {5} {6} {7}"
		args := []string{"n", "k", "x", "y", "t.0", "sizeof(q)", "sizeof(s)", "sizeof(m)"}
		if g.IntN(4) == 0 {
			end, values, args = "SPECEND", "{0}", []string{"c"}
		}
		with := func(assert string) string {
			return strings.NewReplacer(end, assert, "SPECEND", "", "END", "").Replace(src)
		}
		prog, err := parse(t, with(fmt.Sprintf(`assert false, format("ends %s", %s);`, values, strings.Join(args, ", "))))
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		r := prog.Check(t.Context(), prog.Test("tc"), p.Options{Schedules: 1, MaxSteps: 10000, Workers: 1})
		if r.Bug == nil {
			t.Fatalf("seed %d: no end\n%s", seed, src)
		}
		_, got, ok := strings.Cut(r.Bug.Msg, "ends ")
		if !ok {
			continue // a q[0] of an empty q, say
		}
		ran++
		var is []string
		for j, v := range strings.Fields(got) {
			is = append(is, args[j]+" == "+v)
		}
		claim := "assert !(" + strings.Join(is, " && ") + ");"
		src = with(claim)
		line := 1 + strings.Count(src[:strings.Index(src, claim)], "\n") //nolint:gocritic // it is there
		prog, err = parse(t, src)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 50 * time.Millisecond, Unroll: i % 3})
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		if !slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool { return o.At.Line == line }) {
			t.Errorf("seed %d: proved that it doesn't end as it does\n%s", seed, src)
		}
	}
	t.Logf("%d programs", ran)
	if ran < *randomLoops*3/4 {
		t.Errorf("only %d of %d programs came to their end", ran, *randomLoops)
	}
}
