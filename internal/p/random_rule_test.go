package p_test

import (
	"flag"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomRules     = flag.Int("random-rules", 100, "rules TestRandomRules makes")
	randomRulesFrom = flag.Uint64("random-rules-from", 1, "the seed of the first")
)

const ruledProgram = `event eA; event eB;
pure isA(e: event): bool = e is eA;
pure other(e: event): bool = inflight e && !(e is eB);
pure waited(m: M): bool = exists (e: event) :: inflight e && e targets m;
machine M {
  var n: int; var s: set[int];
  start state S { entry { send this, eA; n = 1; } on eA do { s += (7); goto T; } ignore eB; }
  state T { entry { send this, eB; n = 2; } on eB do { n = 3; s += (n); } ignore eA; }
}
init-condition forall (m: M) :: m.n == 0 && sizeof(m.s) == 0;
`

// ruleGen makes a rule; events, ints and machines are the variables bound around the point it is at.
type ruleGen struct {
	picker
	events, ints, machines []string
}

func (g *ruleGen) atom() string {
	of := []string{"0 == 0", "0 == 1"}
	if len(g.machines) > 0 {
		m := g.one(g.machines...)
		of = []string{m + " is S", m + " is T", m + ".n == 0", m + ".n < 2", m + ".n < 3", "waited(" + m + ")", "7 in " + m + ".s"}
	}
	if len(g.ints) > 0 && g.IntN(3) > 0 {
		x := g.one(g.ints...)
		of = []string{x + " == 7", x + " == 0", x + " > 5", x + " <= 3", x + " < 0", x + " == " + g.one(g.ints...)}
		if len(g.machines) > 0 {
			m := g.one(g.machines...)
			of = append(of, x+" in "+m+".s", x+" in "+m+".s", x+" < "+m+".n", x+" == "+m+".n")
		}
	}
	if len(g.events) > 0 && g.IntN(3) > 0 {
		e := g.one(g.events...)
		of = []string{e + " is eA", e + " is eB", "inflight " + e, "sent " + e, e + " == " + g.one(g.events...), "isA(" + e + ")", "other(" + e + ")"}
		if len(g.machines) > 0 {
			of = append(of, e+" targets "+g.one(g.machines...))
		}
	}
	return "(" + g.one(of...) + ")"
}

func (g *ruleGen) formula(depth int) string {
	if depth == 0 {
		return g.atom()
	}
	switch g.IntN(8) {
	case 0, 1, 2, 3:
		return "(" + g.formula(depth-1) + g.one(" && ", " || ", " || ", " ==> ", " ==> ", " == ") + g.formula(depth-1) + ")"
	case 4:
		return "!" + g.formula(depth-1)
	case 5:
		return g.quantifier(depth)
	}
	return g.atom()
}

// quantifier binds an event, an int or a machine, mostly with a guard as people write it.
func (g *ruleGen) quantifier(depth int) string {
	was := *g
	defer func() { *g = was }()
	quant, then := "forall", " ==> "
	if g.IntN(2) == 0 {
		quant, then = "exists", " && "
	}
	bound, guard := "", ""
	switch g.IntN(3) {
	case 0:
		m := g.one("m", "w")
		bound, g.machines = m+": M", append(slices.Clone(g.machines), m)
	case 1:
		x := g.one("i", "j")
		bound, g.ints = x+": int", append(slices.Clone(g.ints), x)
		guard = "(" + g.one(x+" == 7", x+" > 1 && "+x+" < 9", x+" > 5", g.atom()) + ")"
	default:
		e := g.one("e", "f")
		bound, g.events = e+": event", append(slices.Clone(g.events), e)
		guard = g.one("inflight ", "inflight ", "sent ") + e
	}
	if guard == "" || g.IntN(3) == 0 {
		return "(" + quant + " (" + bound + ") :: " + g.formula(depth-1) + ")"
	}
	return "(" + quant + " (" + bound + ") :: " + guard + then + g.formula(depth-1) + ")"
}

// TestRandomRules: what the explicit search says of a random rule, the solver says too: a rule that it calls model-checked has no
// trace, and one it has a trace for has one in the solver's steps, where that searches them all.
func TestRandomRules(t *testing.T) {
	t.Parallel()
	const depth = 5 // the steps of ruledProgram with one machine
	answered := 0
	for i := range *randomRules {
		seed := *randomRulesFrom + uint64(i)                          //nolint:gosec // a count
		g := &ruleGen{picker: picker{rand.New(rand.NewPCG(seed, 0))}} //nolint:gosec // a test's rules
		rule := g.quantifier(3)
		search := func(explore, depth int) *p.VerifyResult {
			prog, err := parse(t, ruledProgram+"invariant rule: "+rule+";\nProof { prove rule; }\n")
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, rule)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: time.Second, Machines: 1,
				Messages: 1, Depth: depth, SearchTimeout: 2 * time.Second, Explore: explore})
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, rule)
			}
			for _, c := range res.Counterexamples {
				if c.Unbroken != "" && !strings.HasPrefix(c.Unbroken, "the interpreter can't evaluate it there") {
					t.Errorf("seed %d: %s\n%s", seed, c.Unbroken, rule)
				}
			}
			return res
		}
		explored := search(1000, 0)
		found := slices.ContainsFunc(explored.Counterexamples, func(c p.Counterexample) bool { return c.Explicit })
		if !found && !explored.Exhausted {
			continue // left to the solver
		}
		answered++
		solved := search(0, depth)
		all := len(solved.Search.Unknown) == 0 && slices.Equal(solved.Search.Reached, []int{depth})
		if traced := len(solved.Counterexamples) > 0; traced != found && (traced || all) {
			t.Errorf("seed %d: the explicit search has a trace: %v, the solver: %v\n%s", seed, found, traced, rule)
		}
	}
	t.Logf("%d of %d rules answered by the explicit search", answered, *randomRules)
	if answered*4 < *randomRules {
		t.Errorf("only %d of %d rules answered by the explicit search", answered, *randomRules)
	}
}
