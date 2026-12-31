package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomProofs    = flag.Int("random-proofs", 10, "programs TestRandomProofs makes")
	randomProofFrom = flag.Uint64("random-proofs-from", 1, "the seed of the first")
)

// randomHandler writes a machine whose one handler computes with ints, sets, maps, seqs and tuples, calls functions, loops,
// chooses and raises, and leaves what came out in o0 to o3.
type randomHandler struct {
	picker
	b     strings.Builder
	loops int
	pure  bool // in a function without effects or choices: only its parameters and locals
}

func (g *randomHandler) num(depth int) string {
	if depth == 0 || g.IntN(3) == 0 {
		if g.pure {
			return g.one("a", "b", "u", "1", "2", "-1", "3")
		}
		return g.one("x", "x", "y", "u", "v", "u", "v", "t.a", "0", "1", "2", "3", "-1", "-2")
	}
	d := depth - 1
	k := g.IntN(20)
	if g.pure {
		k = g.IntN(9)
	}
	switch {
	case k < 3:
		return fmt.Sprintf("(%s + %s)", g.num(d), g.num(d))
	case k < 5:
		return fmt.Sprintf("(%s - %s)", g.num(d), g.num(d))
	case k < 6:
		return fmt.Sprintf("(%s * %s)", g.num(d), g.one("2", "3", "-1", "-2"))
	case k < 8:
		return fmt.Sprintf("(%s %s %s)", g.num(d), g.one("/", "%"), g.one("2", "3", "-2", "-3"))
	case k < 9:
		return "-" + g.one("(1 + 1)", "(2)")
	case k < 12:
		return fmt.Sprintf("Calc(%s, %s)", g.num(d), g.num(d))
	case k < 14:
		return "Bump(" + g.num(d) + ")"
	case k < 16:
		return "sizeof(" + g.one("s", "s2", "m", "q", "q2", "mq") + ")"
	case k < 17:
		return g.one("choose(2)", "choose(3)")
	case k < 18:
		return "t.b.c"
	default:
		return "Get(" + g.one("m", "m2") + ", " + g.num(d) + ")"
	}
}

func (g *randomHandler) cond(depth int) string {
	k := g.IntN(14)
	if g.pure {
		k = g.IntN(5)
	}
	switch {
	case k < 4 || depth == 0:
		return fmt.Sprintf("%s %s %s", g.num(1), g.one("<", "<=", ">", ">=", "==", "!="), g.num(1))
	case k < 5:
		return "!(" + g.cond(depth-1) + ")"
	case k < 7:
		return fmt.Sprintf("(%s) %s (%s)", g.cond(depth-1), g.one("&&", "||"), g.cond(depth-1))
	case k < 9:
		return fmt.Sprintf("%s in %s", g.num(1), g.one("s", "s2", "m", "m2", "mq"))
	case k < 11:
		return g.one("s == s2", "m == m2", "q == q2", "t == t2", "s != s2", "q != q2", "t.b == t2.b")
	case k < 12:
		return "Touch(" + g.num(1) + ")"
	default:
		return "$"
	}
}

func (g *randomHandler) block(depth int, loop bool) {
	for range 1 + g.IntN(3) {
		g.stmt(depth, loop)
	}
}

func (g *randomHandler) stmt(depth int, loop bool) {
	w := func(format string, args ...any) { fmt.Fprintf(&g.b, format+" ", args...) }
	k := g.IntN(43)
	switch {
	case k < 8:
		w("%s = %s;", g.one("x", "y", "u", "v"), g.num(2))
	case k < 9:
		w("t = (a = %s, b = (c = %s, d = %s));", g.num(1), g.num(1), g.one("true", "false", "$"))
	case k < 10:
		w("%s;", g.one("t2 = t", "t = t2", "t.b = t2.b", "s2 = s", "s = s2", "m2 = m", "m = m2", "q2 = q", "q = q2"))
	case k < 12:
		w("%s = %s;", g.one("t.a", "t2.a", "t.b.c", "t2.b.c"), g.num(1))
	case k < 15:
		w("%s %s (%s);", g.one("s", "s", "s2"), g.one("+=", "+=", "-="), g.num(1))
	case k < 18:
		w("%s[%s] = %s;", g.one("m", "m", "m2"), g.num(1), g.num(1))
	case k < 19:
		w("%s -= (%s);", g.one("m", "m2", "mq"), g.num(1))
	case k < 21:
		q := g.one("q", "q", "q2")
		w("%s += (%s, %s);", q, g.one("0", "sizeof("+q+")"), g.num(1))
	case k < 22:
		w("if (sizeof(q) > 1) { %s }", g.one("q[1] = "+g.num(1)+";", "q -= (0);", "q -= (1);", "u = q[0] - q[1];", "q[0] = q[1];"))
	case k < 24:
		n := g.num(1)
		w("v = %s; if (!(v in mq)) { mq[v] = q; } %s", n, g.one("mq[v] += (0, "+g.num(1)+");", "q2 = mq[v];", "u = sizeof(mq[v]);", "mq[v] = q2;"))
	case k < 31 && depth > 0:
		w("if (%s) {", g.cond(1))
		g.block(depth-1, loop)
		if g.IntN(3) > 0 {
			w("} else {")
			g.block(depth-1, loop)
		}
		w("}")
	case k < 33 && depth > 0 && g.loops < 2:
		i := fmt.Sprintf("i%d", g.loops)
		g.loops++
		w("%s = 0; while (%s < %d) { %s = %s + 1;", i, i, 1+g.IntN(2), i, i)
		g.block(depth-1, true)
		w("}")
	case k < 35 && depth > 0 && g.loops < 2:
		e := fmt.Sprintf("e%d", g.loops)
		g.loops++
		w("foreach (%s in %s) { u = u + %s;", e, g.one("s", "s2", "keys(m)", "q"), e)
		g.block(depth-1, true)
		w("}")
	case k < 36 && loop:
		w("if (%s) { %s; }", g.cond(1), g.one("break", "continue"))
	case k < 37:
		w("if (sizeof(s) > 0) { v = choose(s); }")
	case k < 38 && depth < 2:
		w("if (%s) { Leave(u, v); return; }", g.cond(1))
	case k < 39:
		w("Swap();")
	case k < 41: // may fail
		w("%s", g.one("u = q["+g.num(1)+"];", "v = m["+g.num(1)+"];", "assert "+g.cond(1)+";", "u = v / "+g.num(1)+";",
			"q -= ("+g.num(1)+");", "m += ("+g.num(1)+", "+g.num(1)+");", "q["+g.num(1)+"] = u;", "v = choose(s2);",
			"assert exists (a: M) :: a == this && a."+g.one("x", "y")+g.one(" < ", " == ", " != ")+g.one("u", "v", "0", "1")+";"))
	case k < 42: // a rule reads what the handler wrote
		w("assert forall (a: M) :: a == this ==> a.x == x && a.y == y && a.s == s && a.m2 == m2 && a.t == t;")
	default:
		w("u = Bump(v) - Calc(u, %s);", g.num(1))
	}
}

func newRandomHandler(seed uint64) string {
	g := &randomHandler{picker: picker{rand.New(rand.NewPCG(seed, 1))}} //nolint:gosec // a test's programs
	w := func(format string, args ...any) { fmt.Fprintf(&g.b, format, args...) }
	w(`event eGo; event eOut: (int, int);
type tIn = (c: int, d: bool);
machine M {
  var n: int; var x: int; var y: int; var o0: int; var o1: int; var o2: int; var o3: int;
  var s: set[int]; var s2: set[int]; var m: map[int, int]; var m2: map[int, int]; var q: seq[int]; var q2: seq[int];
  var mq: map[int, seq[int]]; var t: (a: int, b: tIn); var t2: (a: int, b: tIn);
  start state S {
    entry { send this, eGo; }
    on eGo do { if (n == 0) { n = 1; Work(); } }
    on eOut do (o: (int, int)) { o3 = o.0 - o.1 * 2; }
  }
`)
	g.pure = true
	w("  fun Calc(a: int, b: int): int { var u: int; u = %s; if (%s) { return %s; } ", g.num(2), g.cond(1), g.num(1))
	w("%s return %s; }\n", g.one("", "u = u + a;", "while (u < 0) { u = u + 5; if (u > 2) { return b; } }"), g.num(1))
	g.pure = false
	w("  fun Bump(a: int): int { %s = %s + a; return %s; }\n", g.one("x", "y"), g.one("x", "y"), g.one("x", "y", "a", "x - y"))
	w("  fun Touch(a: int): bool { %s return %s; }\n", g.one("s += (a);", "m[a] = x;", "y = a;"), g.one("a > 1", "a in s", "$", "x == y"))
	w("  fun Get(c: map[int, int], k: int): int { if (k in c) { return c[k]; } return %s; }\n", g.one("-1", "0", "k", "y"))
	w("  fun Swap() { var c: set[int]; c = s; s = s2; s2 = c; %s }\n", g.one("", "s += (x);", "s2 -= (y);", "x = sizeof(c);"))
	w("  fun Leave(u: int, v: int) { o0 = x * 3 + y; o1 = %s; o2 = %s; %s }\n",
		g.one("u", "v", "u - v", "sizeof(s) * 4 + sizeof(m)", "Get(m, u)", "Get(m2, v)"),
		g.one("sizeof(q) * 4 + sizeof(s2)", "t.a - t2.b.c", "Get(m, x)", "u", "sizeof(mq) + sizeof(m2) * 4"),
		g.one("", "raise eOut, (u, v);", "if (sizeof(q) > 0) { o3 = q[0]; }", "if (1 in s) { o3 = 1; }", "if (t.b == t2.b) { o3 = 2; }"))
	w("  fun Work() { var u: int; var v: int; var i0: int; var i1: int; var e0: int; var e1: int;\n    ")
	for range 3 + g.IntN(4) {
		g.stmt(2, false)
	}
	w("\n    Leave(u, v);\n  }\n}\n")
	starts := []string{ // an invariant each
		fmt.Sprintf("0 <= a.x && a.x <= %d && a.y == %d && a.o0 == 0 && a.o1 == 0 && a.o2 == 0 && a.o3 == 0", g.IntN(2), g.IntN(5)-2),
		"a.s == default(set[int]) && a.s2 == default(set[int]) && a.m == default(map[int, int])",
		"a.m2 == default(map[int, int]) && a.q == default(seq[int]) && a.q2 == default(seq[int])",
		"a.mq == default(map[int, seq[int]]) && a.t == default((a: int, b: tIn)) && a.t2 == default((a: int, b: tIn))",
	}
	w("init-condition forall (a: M) :: a.n == 0 && %s;\n", strings.Join(starts, " && "))
	w("Theorem Start {\n  invariant once: forall (a: M) :: a.n == 0 || a.n == 1;\n  invariant noOut: forall (e: eOut) :: sent e ==> false;\n")
	for k, is := range starts {
		w("  invariant start%d: forall (a: M) :: a.n == 0 ==> %s;\n", k, is)
	}
	w("}\n")
	return g.b.String()
}

var outcomeAt = regexp.MustCompile(`\bo[0-3] = (-?\d+)`)

// TestRandomProofs: on random handlers, verify proves neither that an end the interpreter comes to is out of reach nor
// that no step fails where one does. It should prove most of what holds, or it would say nothing.
func TestRandomProofs(t *testing.T) {
	t.Parallel()
	const ends = 4 // of one program, each claimed out of reach
	var claimed, whole, held, failing, wrong int
	for i := range *randomProofs {
		seed := *randomProofFrom + uint64(i) //nolint:gosec // a count
		src := newRandomHandler(seed)
		verify := func(src string, o p.VerifyOptions) *p.VerifyResult {
			prog, err := parse(t, src)
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, src)
			}
			o.Workers, o.Messages = 4, 1
			res, err := prog.Verify(t.Context(), o)
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, src)
			}
			return res
		}
		// each round asks for an end not among those known
		var known []string
		fails, complete := false, false
		for len(known) < ends && !complete {
			res := verify(src+"Theorem None { invariant ended: forall (a: M) :: a.n == 1 ==> "+either(known)+"; }\nProof none { prove None; }\n",
				p.VerifyOptions{Strategy: p.StrategySearch, Machines: 1, SearchTimeout: searchTime, Explore: 20000, Initial: 8})
			end := ""
			for _, c := range res.Counterexamples {
				if !c.Explicit {
					continue
				}
				if c.What != "invariant None_ended" {
					fails = true
					continue
				}
				if at := outcomeAt.FindAllStringSubmatch(strings.Join(c.Steps[len(c.Steps)-1].State, " "), -1); len(at) == 4 {
					end = fmt.Sprintf("a.o0 == %s && a.o1 == %s && a.o2 == %s && a.o3 == %s", at[0][1], at[1][1], at[2][1], at[3][1])
				}
			}
			if end == "" {
				complete = len(res.Search.Unexplored) == 0
				break
			}
			if slices.Contains(known, end) {
				t.Fatalf("seed %d: %s found twice\n%s", seed, end, src)
			}
			known = append(known, end)
		}
		var claims strings.Builder
		for k, end := range known {
			fmt.Fprintf(&claims, "Theorem Never%d { invariant n: forall (a: M) :: a.n == 1 ==> !(%s); }\nProof never%[1]d { prove Never%[1]d using Start; }\n", k, end)
		}
		if fails {
			claims.WriteString("Proof fails { prove default using Start; }\n")
		} else {
			claims.WriteString("Proof base { prove Start; }\n")
		}
		if complete && !fails {
			claims.WriteString("Theorem All { invariant all: forall (a: M) :: a.n == 1 ==> " + either(known) + "; }\nProof all { prove All using Start; }\n")
		}
		res := verify(src+claims.String(), p.VerifyOptions{Strategy: p.StrategyProof, Timeout: 2 * time.Second, Unroll: 3})
		for _, r := range res.Results {
			name, _, _ := strings.Cut(r.Name, ":")
			proved := len(r.Failures()) == 0 || strings.HasPrefix(name, "never") && len(r.Proved) > 0 // though a step may fail
			switch {
			case strings.HasPrefix(name, "never"):
				if claimed++; proved {
					wrong++
					k, _ := strconv.Atoi(strings.TrimPrefix(name, "never"))
					t.Errorf("seed %d: proved out of reach, but the interpreter ends there: %s\n%s", seed, known[k], src)
				}
			case name == "fails":
				if failing++; proved {
					wrong++
					t.Errorf("seed %d: proved that no step fails, but one does\n%s", seed, src)
				}
			case name == "all":
				if whole++; proved {
					held++
				}
			case name == "base" && !proved:
				t.Errorf("seed %d: Start isn't proved: %v", seed, failures(res))
			}
		}
	}
	t.Logf("%d false claims of an end out of reach and %d of no failing step, %d of them proved; %d of %d complete lists of ends proved",
		claimed, failing, wrong, held, whole)
	if *randomProofs >= 20 && held*2 < whole {
		t.Errorf("only %d of %d true claims proved: the false ones say little", held, whole)
	}
}

// either is one of ends, as a condition on machine a.
func either(ends []string) string {
	if len(ends) == 0 {
		return "false"
	}
	return "(" + strings.Join(ends, ") || (") + ")"
}
