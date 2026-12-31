package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"regexp"
	"slices"
	"strconv"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomRecursion     = flag.Int("random-recursion", 8, "failing programs TestRandomRecursion makes")
	randomRecursionFrom = flag.Uint64("random-recursion-from", 1, "the seed of the first")
)

// What each program calls itself through, until its fuel is used up: a machine's functions and raised events, or a spec's.
const (
	machineRecursion = `event eX: int; event eR: int;
machine M {
  var n: int; var k: int; var fuel: int;
  start state S {
    entry { n = 0; k = 0; fuel = 0; f(FIRST); }
    on eR do (d: int) { BODY if (more()) { CALL } }
    ignore eX;
  }
  fun more(): bool { fuel = fuel + 1; return fuel < 25; }
  fun plus(a: int): int { n = n + a; return a + 1; }
  fun f(d: int) { BODY if (more()) { CALL BODY } BODY }
  fun g(d: int) { BODY if (more()) { CALL } BODY }
  fun h(d: int): int { BODY if (more()) { k = h(d + 1); } BODY return n; }
  fun w(d: int) { BODY if (more()) { CALL send this, eX, d; receive { case eX: (v: int) { BODY CALL } } } BODY }
}
Proof { prove default; }
test tc [main=M]: { M };
`
	// told is M's x each time
	specRecursion = `event eX: int; event eR: int;
spec Seen observes eX {
  var n: int; var k: int; var fuel: int; var told: int;
  start state S {
    on eX do (d: int) { told = told + 1; n = 0; k = 0; fuel = 0; GO }
    on eR do (d: int) { BODY if (more()) { CALL } }
  }
  state A {
    entry (d: int) { BODY if (more()) { GO } }
    on eR do (d: int) { BODY if (more()) { GO } }
    on eX do (d: int) { told = told + 1; n = 0; k = 0; fuel = 0; GO }
  }
  state B {
    entry (d: int) { BODY if (more()) { if (d % 3 == 0) { GO } f(d); } }
    on eR do (d: int) { BODY goto A, d; }
    on eX do (d: int) { told = told + 1; n = 0; k = 0; fuel = 0; GO }
  }
  fun more(): bool { fuel = fuel + 1; return fuel < 25; }
  fun plus(a: int): int { n = n + a; return a + 1; }
  fun f(d: int) { BODY if (more()) { CALL BODY } BODY }
  fun g(d: int) { BODY if (more()) { CALL } }
  fun h(d: int): int { BODY if (more()) { k = h(d + 1); } BODY return n; }
}
machine M {
  var x: int;
  start state S { entry { x = 1; announce eX, FIRST; x = 2; announce eX, FIRST; x = 3; announce eX, FIRST; x = 0; } ignore eX, eR; }
}
init-condition forall (m: M) :: m.x == 0;
invariant zero: forall (m: M) :: m.x == 0;
Proof { prove zero; prove default using zero; }
test tc [main=M]: assert Seen in { M };
`
)

// A machine's variable as code reads it (seen), in place of a rule about it, which only a proof reads.
var readsMachine = regexp.MustCompile(`SEEN != (\d+)`)

type recursionGen struct{ picker }

// body is a statement of code with a parameter d; one that may fail is on a line of its own.
func (g recursionGen) body() string {
	if g.IntN(3) > 0 {
		return g.one("", "n = n + 1;", "k = k + 2;", "k = plus(k);", "k = n - d;", "n = n + d;")
	}
	v, c := g.one("n", "k", "d"), g.IntN(16)
	return "\n" + g.one(fmt.Sprintf("assert %s != %d;", v, c), fmt.Sprintf("assert %s < %d;", v, 12+c), fmt.Sprintf("if (7 / (%s - %d) == 1) { }", v, c),
		fmt.Sprintf("assert %s < %d || SEEN != %d;", v, c, 1+c%3)) + "\n"
}

// program is a program to run, and the same one to prove.
func (g recursionGen) program() (run, proof string) {
	src, seen, rule := machineRecursion, "k != $1", "(forall (m: M) :: m == this ==> m.k != $1)"
	calls := []string{"f(d - 1);", "f(d + 1);", "g(n);", "g(d - 1);", "k = h(d);", "k = h(k + 1); f(d);", "if (d > 3) { f(d - 1); } else { g(d); }",
		"while (more()) { f(d); }", "f(d + 1); f(d + 2);", "if (k > 9) { raise eR, k; } f(d + 1);", "raise eR, d + 1;"}
	switch g.IntN(3) {
	case 0:
		src, seen, rule = specRecursion, "told != $1", "(forall (m: M) :: m.x != $1)"
		calls = append(calls, "goto A, d + 1;", "goto B, n;")
	case 1:
		calls = append(calls, "w(d - 1);", "w(n);", "w(d + 1);")
	}
	src = regexp.MustCompile("CALL|GO|BODY|FIRST").ReplaceAllStringFunc(src, func(name string) string {
		switch name {
		case "CALL":
			return g.one(calls...)
		case "GO":
			return g.one("goto A, d + 1;", "goto B, n;", "f(d);", "raise eR, d;")
		case "FIRST":
			return strconv.Itoa(g.IntN(20))
		default:
			return g.body()
		}
	})
	return readsMachine.ReplaceAllString(src, seen), readsMachine.ReplaceAllString(src, rule)
}

var failsAt = regexp.MustCompile(`:(\d+):\d+: (assertion failed|division by zero)`)

// TestRandomRecursion: where a run fails in recursion, however deep, verify doesn't prove that it can't.
func TestRandomRecursion(t *testing.T) {
	t.Parallel()
	failed := 0
	for seed := *randomRecursionFrom; failed < *randomRecursion; seed++ {
		g := recursionGen{picker{rand.New(rand.NewPCG(seed, 0))}} //nolint:gosec // reproducible
		run, proof := g.program()
		prog, err := parse(t, run)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, run)
		}
		r := prog.Check(t.Context(), prog.Test("tc"), p.Options{Schedules: 1, MaxSteps: 1000, Workers: 1})
		if r.Bug == nil {
			continue
		}
		at := failsAt.FindStringSubmatch(r.Bug.Msg)
		if at == nil {
			t.Fatalf("seed %d: %s\n%s", seed, r.Bug.Msg, run)
		}
		failed++
		line, _ := strconv.Atoi(at[1])
		if prog, err = parse(t, proof); err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, proof)
		}
		res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 50 * time.Millisecond, Unroll: 1})
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, proof)
		}
		if !slices.ContainsFunc(res.Failures(), func(o p.Obligation) bool { return o.At.Line == line }) {
			t.Errorf("seed %d: %s, but proved that it doesn't\n%s", seed, r.Bug.Msg, proof)
		}
	}
}
