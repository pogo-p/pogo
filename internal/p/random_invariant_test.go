package p_test

import (
	"cmp"
	"flag"
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomInvariants     = flag.Int("random-invariants", 7, "worlds TestRandomInvariants makes; it leaves out those where little happens")
	randomPoints         = flag.Int("random-points", 2, "worlds TestRandomPoints makes; it leaves out those where little happens")
	randomPointsFrom     = flag.Uint64("random-points-from", 6, "the seed of the first")
	randomInvariantsFrom = flag.Uint64("random-invariants-from", 1, "the seed of the first")
)

// fact is something that may hold of machine w.
func (g *randomProgram) fact(w string) string {
	f := g.one("W.n == 0", "W.n < 2", "W.n > 0", "W.peer == W", "W.peer == W.boss", "W.boss == W", "W.boss in W.ws", "W.peer in W.ws",
		"W in W.ws", "sizeof(W.ws) < 2", "sizeof(W.ws) == 0", "W is I", "W is S", "W is T", "Once.who == W", "Once.n == 0", "Once.who == null",
		"(exists (e: eA) :: inflight e && e targets W)", "(exists (e: eB) :: inflight e && e targets W)",
		"(exists (e: eA) :: sent e && e targets W)", "(exists (e: eB) :: sent e && e targets W)",
		"(exists (e: eA) :: inflight e && e.m == W)", "(exists (e: eB) :: sent e && e.m == W && !(e targets W))")
	f = strings.ReplaceAll(f, "W", w)
	if g.IntN(2) == 0 {
		return "!(" + f + ")"
	}
	return f
}

var bareSend = regexp.MustCompile(`send (\w+), (e[AB]), (\w+);`)

// named gives the messages' machine a name, as invariants can't speak of a bare payload.
func named(src string) string {
	src = strings.NewReplacer("event eA: machine; event eB: machine;", "event eA: (m: machine); event eB: (m: machine);",
		"do (m: machine) { var dst: machine; ", "do (got: (m: machine)) { var dst: machine; var m: machine; m = got.m; ",
		"(r: machine) { ", "(got: (m: machine)) { var r: machine; r = got.m; ").Replace(src)
	return bareSend.ReplaceAllString(src, "send $1, $2, (m = $3,);")
}

const usual = 9 // of the claims, those that most worlds keep and the others rest on

// claims are invariants of a random world: the usual ones, then random ones.
func (g *randomProgram) claims() []string {
	out := []string{
		"forall (w: W) :: 0 <= w.n && w.n <= 2",
		"forall (w: W) :: w.peer is W && w.boss is W",
		"forall (w: W, m: machine) :: m in w.ws ==> m is W",
		"forall (w: W) :: !(w is U) && !(w is V)",
		"forall (w: W) :: w is I ==> w.n == 0 && w.peer == w && sizeof(w.ws) == 0",
		"forall (e: eA, m: machine) :: sent e && e targets m ==> m is W && e.m is W",
		"forall (e: eB, m: machine) :: sent e && e targets m ==> m is W && e.m is W",
		"Once.n == 0 || Once.n == 1",
		"Once.who == null || Once.who is W",
	}
	for range 50 {
		c := g.fact("w")
		for range g.IntN(3) {
			c += " || " + g.fact("w")
		}
		out = append(out, "forall (w: W) :: "+c)
	}
	for range 30 {
		out = append(out, fmt.Sprintf("forall (a: W, b: W) :: %s ==> %s || %s",
			g.one("a != b", "a.peer == b", "a.boss == b", "b in a.ws", "a.peer == b.peer"), g.fact("a"), g.fact("b")))
	}
	return out
}

// mustVerify is verify's result on src, which seed made.
func mustVerify(t *testing.T, seed uint64, src string, o p.VerifyOptions) *p.VerifyResult {
	t.Helper()
	prog, err := parse(t, src)
	if err != nil {
		t.Fatalf("seed %d: %v\n%s", seed, err, src)
	}
	o.Workers, o.Timeout = 4, time.Second
	res, err := prog.Verify(t.Context(), o)
	if err != nil {
		t.Fatalf("seed %d: %v\n%s", seed, err, src)
	}
	return res
}

// theorem claims those of claims named by ks.
func theorem(claims []string, ks []int) string {
	var b strings.Builder
	b.WriteString("Theorem T {\n")
	for _, k := range ks {
		fmt.Fprintf(&b, "  invariant c%d: %s;\n", k, claims[k])
	}
	return b.String() + "}\n"
}

// inductive is the most of the claims ks that verify proves together: without those that a step may break, until none is
// left out. All of these hold, or a proof is wrong; and what it would prove wrongly alone, it does here too.
func inductive(t *testing.T, seed uint64, src string, claims []string, ks []int) []int {
	t.Helper()
	for before := -1; before != len(ks) && len(ks) > 0; {
		before = len(ks)
		proved := mustVerify(t, seed, src+theorem(claims, ks)+"Proof { prove T; }\n", p.VerifyOptions{Strategy: p.StrategyProof}).Results[0].Proved
		ks = slices.DeleteFunc(ks, func(k int) bool { return !slices.Contains(proved, fmt.Sprintf("T_c%d", k)) })
	}
	return ks
}

// TestRandomInvariants: in random worlds of machines that send each other messages, verify proves no invariant that the
// interpreter breaks, and no step safe that fails. It should prove some of the others.
func TestRandomInvariants(t *testing.T) {
	t.Parallel()
	const most = 8 // random claims of a world to prove, of those that the interpreter breaks and of the others
	var worlds, broken, failing, others, held, wrong int
	for i := range *randomInvariants {
		seed := *randomInvariantsFrom + uint64(i) //nolint:gosec // a count
		g := randomWorld(seed, 1, false)
		src, claims := named(g.b.String()), g.claims()
		var all []int
		for k := range claims {
			all = append(all, k)
		}

		after := map[int]int{} // the steps the interpreter takes to break a claim
		var fails []string     // where a step fails
		for _, c := range mustVerify(t, seed, src+theorem(claims, all)+"Proof { prove T; prove default; }\n", p.VerifyOptions{Strategy: p.StrategySearch,
			Machines: 2 + i%2, Messages: 1, SearchTimeout: searchTime, Explore: 20000, ExploreTimeout: 5 * time.Second, Initial: 100}).Counterexamples {
			if !c.Explicit || !c.Broken {
				continue
			}
			var k int
			if _, err := fmt.Sscanf(c.What, "invariant T_c%d", &k); err == nil {
				after[k] = len(c.Steps)
			} else {
				fails = append(fails, fmt.Sprint(c.What, " ", c.At))
			}
		}

		// those that hold for longest say the most, as a proof that forgets some step takes them for true
		out := slices.SortedFunc(maps.Keys(after), func(a, b int) int { return cmp.Or(after[b]-after[a], a-b) })
		if len(out) < most || after[out[3]] < 4 {
			continue
		}
		worlds++
		rest := slices.DeleteFunc(all, func(k int) bool { return after[k] > 0 })
		first, _ := slices.BinarySearch(rest, usual)
		rest = rest[:min(len(rest), first+most)]
		broken, failing, others = broken+most, failing+len(fails), others+len(rest)-first

		proved := inductive(t, seed, src, claims, slices.Concat(rest, out[:most]))
		for _, k := range proved {
			if after[k] > 0 {
				wrong++
				t.Errorf("seed %d: proved %s, but the interpreter breaks it\n%s%s", seed, claims[k], src, theorem(claims, proved))
			} else if k >= usual {
				held++
			}
		}
		if len(fails) == 0 || len(proved) == 0 {
			continue
		}
		var unproved []string
		for _, f := range mustVerify(t, seed, src+theorem(claims, proved)+"Proof { prove default using T; }\n", p.VerifyOptions{Strategy: p.StrategyProof}).Failures() {
			unproved = append(unproved, fmt.Sprint(f.What, " ", f.At))
		}
		for _, at := range fails {
			if !slices.Contains(unproved, at) {
				wrong++
				t.Errorf("seed %d: proved that this doesn't fail, but it does: %s\n%s%s", seed, at, src, theorem(claims, proved))
			}
		}
	}
	t.Logf("%d worlds: %d broken invariants and %d failing steps, %d of them proved; %d of %d random ones that nothing breaks proved",
		worlds, broken, failing, wrong, held, others)
	if worlds >= 10 && held*5 < others {
		t.Errorf("only %d of %d proved: the broken ones say little", held, others)
	}
}

// running is a marked world as a test: Main starts a few copies as the init conditions allow, and a run that comes to a
// point with some n satisfies the scenario for both.
func (g *randomProgram) running(copies int) string {
	src := strings.Replace(named(g.b.String()[:g.inits]), "start state I { entry { ",
		"start state I { entry (b: machine) { peer = this; boss = b; if (b == null) { boss = this; } ", 1)
	src = strings.Replace(src, "entry { send this, eTick; }", "entry (s: (w: machine, v: machine)) { w = s.w; v = s.v; send this, eTick; }", 1)
	var b strings.Builder
	b.WriteString(src)
	for k := range 3 * g.mark {
		fmt.Fprintf(&b, "scenario At%d observes eAt { start state S { on eAt do (k: int) { if (k == %[1]d) { goto T; } } } cold state T { ignore eAt; } }\n", k)
	}
	boss := "a"
	if g.own {
		boss = "null"
	}
	b.WriteString("machine Main { start state S { entry { var a: machine; var b: machine; a = new W(null); b = a; ")
	b.WriteString(strings.Repeat("b = new W("+boss+"); ", copies-1))
	b.WriteString("new D((w = a, v = b)); new D((w = b, v = a)); } } }\ntest tc [main=Main]: { Main, W, D };\n")
	return b.String()
}

// TestRandomPoints: in random worlds, verify proves of no point in a handler, with the n it has there, that machines never
// come to it where a run of check does. Few steps come to each, so a proof that leaves a step out is found out. Unlike the
// explicit search, check runs receives.
func TestRandomPoints(t *testing.T) {
	t.Parallel()
	const enough = 10 // points come to in a world where something happens
	var worlds, points, wrong int
	for i := range *randomPoints {
		seed := *randomPointsFrom + uint64(i) //nolint:gosec // a count
		g := randomWorld(seed, 1, true)
		ran := map[int]bool{} // the claims below that a run of check breaks
		for copies := 2; copies <= 3; copies++ {
			prog, err := parse(t, g.running(copies))
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, g.running(copies))
			}
			for k, c := range prog.Check(t.Context(), prog.Tests[0], p.Options{Schedules: 500, MaxSteps: 200, Workers: 4, Seed: 1}).Coverage {
				if c.Satisfied > 0 {
					ran[k+1] = true
				}
			}
		}
		if len(ran) < enough {
			continue
		}
		worlds, points = worlds+1, points+len(ran)

		claims := []string{"forall (w: W) :: 0 <= w.n && w.n <= 2"}
		for k := range 3 * g.mark {
			claims = append(claims, fmt.Sprintf("forall (w: W) :: !(%d in w.at)", k))
		}
		src := named(g.b.String())
		for _, k := range inductive(t, seed, src, claims, append([]int{0}, slices.Sorted(maps.Keys(ran))...)) {
			if k > 0 {
				wrong++
				t.Errorf("seed %d: proved %s, but in a run one does\n%s\n%s", seed, claims[k], src, g.running(2))
			}
		}
	}
	t.Logf("%d worlds: %d points that a run comes to, %d of them proved out of reach", worlds, points, wrong)
}
