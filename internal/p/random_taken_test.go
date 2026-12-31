package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomTaken     = flag.Int("random-taken", 6, "programs TestRandomTaken makes")
	randomTakenFrom = flag.Uint64("random-taken-from", 1, "the seed of the first")
)

// takingProgram is a machine that sends itself messages and handles, ignores or defers them in each of its states, and claims of which
// of them it hasn't taken.
func takingProgram(seed uint64) (src string, claims []string) {
	g := picker{rand.New(rand.NewPCG(seed, 4))} //nolint:gosec // reproducible
	events, states := []string{"eA", "eB", "eC", "halt"}, []string{"S", "T", "U"}
	var b strings.Builder
	b.WriteString("event eA; event eB; event eC;\nmachine M {\n  var n: int;\n")
	for i, s := range states {
		entry := g.one("", "n = 1;", "receive { case eB: { } }", "receive { case eC: { goto U; } }")
		if i == 0 {
			b.WriteString("  start")
			entry = "send this, eA; send this, " + g.one("eA", "eB") + "; send this, " + g.one("eC", "halt") + "; " + entry
		}
		fmt.Fprintf(&b, "  state %s {\n    entry { %s }\n", s, entry)
		for _, ev := range events {
			does := g.one("ignore EV;", "ignore EV;", "defer EV;", "defer EV;", "on EV do { }", "on EV do { n = 2; }", "on EV goto T;", "on EV goto U;")
			if ev == "halt" && g.IntN(2) == 0 {
				does = "" // it halts the machine
			}
			b.WriteString("    " + strings.ReplaceAll(does, "EV", ev) + "\n")
			claims = append(claims, fmt.Sprintf("forall (e: %s, m: M) :: sent e && e targets m && m is %s ==> inflight e", ev, s),
				fmt.Sprintf("forall (e: %s, m: M) :: sent e && e targets m && m is %s && m.n == 0 ==> inflight e", ev, s))
		}
		b.WriteString("  }\n")
	}
	b.WriteString("}\ninit-condition forall (m: M) :: m.n == 0;\n")
	return b.String(), claims
}

// TestRandomTaken: verify proves of no message that it is still in flight where a machine may have taken it, also with no code run.
func TestRandomTaken(t *testing.T) {
	t.Parallel()
	var broken, held, wrong int
	for i := range *randomTaken {
		seed := *randomTakenFrom + uint64(i) //nolint:gosec // a count
		src, claims := takingProgram(seed)
		all := make([]int, len(claims))
		for k := range claims {
			all[k] = k
		}
		breaks := map[int]bool{}
		for _, c := range mustVerify(t, seed, src+theorem(claims, all)+"Proof { prove T; }\n", p.VerifyOptions{Strategy: p.StrategySearch,
			Machines: 1, Messages: 1, SearchTimeout: searchTime, Explore: 20000}).Counterexamples {
			var k int
			if _, err := fmt.Sscanf(c.What, "invariant T_c%d", &k); err == nil && c.Broken {
				breaks[k] = true
			}
		}
		broken += len(breaks)
		proved := inductive(t, seed, src, claims, all)
		held += len(proved)
		for _, k := range proved {
			if breaks[k] {
				wrong++
				t.Errorf("seed %d: proved %s, but the search breaks it\n%s", seed, claims[k], src)
			}
		}
	}
	t.Logf("%d claims broken, %d of them wrongly proved; %d proved in all", broken, wrong, held)
	if held < *randomTaken {
		t.Errorf("only %d proved: the broken ones say little", held)
	}
}
