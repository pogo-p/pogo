package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomRules     = flag.Int("random-rules", 100, "rules TestRandomRules makes")
	randomRulesFrom = flag.Uint64("random-rules-from", 1, "the seed of the first")
)

const ruledNames = `event eA; event eB; event eC;
pure isA(e: event): bool = e is eA;
pure other(e: event): bool = inflight e && !(e is eB);
pure waited(m: M): bool = exists (e: event) :: inflight e && e targets m;
`

const ruledProgram = ruledNames + `machine M {
  var n: int; var s: set[int];
  start state S { entry { send this, eA; n = 1; } on eA do { s += (7); send this, eC; receive { case eC: { n = 0; } } goto T; } ignore eB; }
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
		of = []string{m + " is S", m + " is T", m + ".n == 0", m + ".n < 2", m + ".n < 3", "waited(" + m + ")", "7 in " + m + ".s",
			"waiting " + m, "waiting " + m + " for eC", "waiting " + m + " for eB"}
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
		of = []string{e + " is eA", e + " is eB", e + " is eC", "inflight " + e, "sent " + e, e + " == " + g.one(g.events...), "isA(" + e + ")", "other(" + e + ")"}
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
	const depth = 6 // the steps of ruledProgram with one machine
	answered := 0
	for i := range *randomRules {
		seed := *randomRulesFrom + uint64(i)                          //nolint:gosec // a count
		g := &ruleGen{picker: picker{rand.New(rand.NewPCG(seed, 0))}} //nolint:gosec // a test's rules
		rule := g.quantifier(3)
		search := func(explore, depth int) *p.VerifyResult {
			res := verifyRule(t, ruledProgram, rule, p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: time.Second, Machines: 1,
				Messages: 1, Depth: depth, SearchTimeout: 2 * time.Second, Explore: explore})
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

// verifyRule is what pogo verify says of src with a rule.
func verifyRule(t *testing.T, src, rule string, o p.VerifyOptions) *p.VerifyResult {
	t.Helper()
	prog, err := parse(t, src+"invariant rule: "+rule+";\nProof { prove rule; }\n")
	if err != nil {
		t.Fatalf("%v\n%s", err, rule)
	}
	res, err := prog.Verify(t.Context(), o)
	if err != nil {
		t.Fatalf("%v\n%s", err, rule)
	}
	return res
}

const recursedProgram = ruledNames + `machine M {
  var n: int; var s: set[int];
  start state S { defer eA, eB, eC; entry { send this, eA; send this, eC; send this, halt; down(12); n = 2; goto T; } }
  state T { ignore eA, eB, eC; }
  fun down(k: int) {
    if (k > 0) { down(k - 1); k = 0; }
    else { receive { case eA: { s += (7); } } receive { case eB: { } case eC: { n = 1; } } }
  }
}
init-condition forall (m: M) :: m.n == 0 && sizeof(m.s) == 0;
`

// TestRandomRuleProofs: a random rule about waiting that a run breaks is never proved.
func TestRandomRuleProofs(t *testing.T) {
	t.Parallel()
	rules := max(1, *randomRules/4)
	var broken, proved atomic.Int32
	t.Run("rules", func(t *testing.T) {
		for i := range rules {
			seed := *randomRulesFrom + uint64(i)                                                   //nolint:gosec // a count
			g := &ruleGen{picker: picker{rand.New(rand.NewPCG(seed, 1))}, machines: []string{"m"}} //nolint:gosec // a test's rules
			waits := "(waiting m for " + g.one("eA", "eB", "eC") + g.one(" && ", " || ", " ==> ") + g.atom() + ")"
			rule := "forall (m: M) :: " + g.one("waiting m && ", "") + g.atom() + " ==> " + g.one("waiting m", waits, waits, "!"+waits)
			for name, src := range map[string]string{"receive": ruledProgram, "recursion": recursedProgram} {
				t.Run(fmt.Sprint(name, seed), func(t *testing.T) {
					t.Parallel()
					found := verifyRule(t, src, rule, p.VerifyOptions{Strategy: p.StrategySearch, Workers: 1, Unroll: 3, Machines: 1, Messages: 1,
						SearchTimeout: 2 * time.Second, Explore: 1000})
					breaks := slices.ContainsFunc(found.Counterexamples, func(c p.Counterexample) bool { return c.Explicit })
					proof := p.VerifyOptions{Strategy: p.StrategyProof, Workers: 1, Unroll: 3, Timeout: 300 * time.Millisecond}
					switch ok := verifyRule(t, src, rule, proof).OK(); {
					case breaks && ok:
						t.Errorf("proved, though a run breaks it:\n%sinvariant rule: %s;", src, rule)
					case breaks:
						broken.Add(1)
					case ok:
						proved.Add(1)
					}
				})
			}
		}
	})
	t.Logf("%d rules broken by a run, %d others proved", broken.Load(), proved.Load())
	if few := int32(rules / 4); broken.Load() < few || proved.Load() < few { //nolint:gosec // a count
		t.Errorf("%d rules broken by a run and %d proved: too few to say much", broken.Load(), proved.Load())
	}
}
