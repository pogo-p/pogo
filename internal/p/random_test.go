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
	randomPrograms = flag.Int("random-programs", 80, "programs TestRandomVerdicts makes")
	randomFrom     = flag.Uint64("random-from", 1, "the seed of the first")
)

// randomProgram writes small programs with a finite state: copies of a machine that keep, compare and pass on each other's
// names, choose, wait in the middle of a step and stop. A handler sends at most as many messages as it takes. Some ask a
// pure function without a body about the copies.
type randomProgram struct {
	picker
	b     strings.Builder
	pure  *randomPure
	depth int  // of the ifs in a handler
	marks bool // a machine keeps in at, and announces, each point of a handler that it comes to with n there: 3 * the point + n
	mark  int  // the points so far
	inits int  // where a world's init conditions start
	own   bool // each copy of a world is its own boss
	nulls bool // some states handle the null event
}

// randomPure is a pure function without a body over the copies: its declaration, conditions that ask it, and statements.
type randomPure struct{ decl, conds, stmts []string }

var randomPures = []randomPure{
	{decl: []string{"pure next(w: W): W;\ninit-condition forall (w: W) :: next(w) is W && next(w) != w;\n",
		"pure next(w: W): W;\ninit-condition forall (w: W) :: next(w) is W;\n",
		"pure next(w: W): W;\ninit-condition forall (w: W) :: next(w) is W && next(next(w)) == w;\n"},
		conds: []string{"peer is W && next(peer as W) == m", "m is W && next(m as W) == this", "m is W && next(m as W) == m"},
		stmts: []string{"if (peer is W) { peer = next(peer as W); } ", "if (m is W) { ws += (next(m as W)); } ", "if (m is W) { announce eDone, next(m as W); } "}},
	{decl: []string{"pure linked(a: W, b: W): bool;\ninit-condition forall (a: W, b: W) :: linked(a, b) == linked(b, a) && !linked(a, a);\n",
		"pure linked(a: W, b: W): bool;\ninit-condition forall (a: W, b: W) :: linked(a, b) ==> !linked(b, a);\n"},
		conds: []string{"peer is W && m is W && linked(peer as W, m as W)", "m is W && linked(m as W, m as W)"},
		stmts: []string{"if (peer is W && m is W && linked(m as W, peer as W)) { peer = m; } else { n = 0; } ", "if (m is W && peer is W && !linked(m as W, peer as W)) { announce eMark, m; } "}},
	{decl: []string{"pure first(): W;\ninit-condition first() is W;\n"},
		conds: []string{"m == first()", "peer == first()", "first() in ws"},
		stmts: []string{"peer = first(); ", "ws -= (first()); ", "announce eDone, first(); "}},
	{decl: []string{"pure team(): set[W];\n", "pure team(): set[W];\ninit-condition exists (w: W) :: w in team();\n"},
		conds: []string{"m is W && (m as W) in team()", "sizeof(team()) == 1", "peer is W && !((peer as W) in team())"},
		stmts: []string{"if (sizeof(team()) > 0) { peer = choose(team()); } ", "if (m is W && (m as W) in team()) { announce eMark, m; } "}},
}

// picker makes a random program's choices.
type picker struct{ *rand.Rand }

func (g picker) one(of ...string) string { return of[g.IntN(len(of))] }

func (g *randomProgram) machine() string { return g.one("m", "peer", "peer", "this", "boss") }

func (g *randomProgram) cond() string {
	if g.pure != nil && g.IntN(2) == 0 {
		return g.one(g.pure.conds...)
	}
	return g.one("$", "$$", "n == 0", "n == 2", "m == peer", "m == this", "m == boss", "m in ws", "peer in ws", "sizeof(ws) > 1", "peer == boss")
}

func (g *randomProgram) received() string {
	return g.one("peer = r;", "peer = r;", "announce eMark, r;", "announce eDone, r;", "announce eDone, m;", "if (r == m) { n = 0; }", "if (r == peer) { announce eDone, r; } peer = m;", "")
}

// stmts writes some statements of a handler of m; where sends, each way through them may send once and mostly does, so
// that messages go round for ever; where waits, it may wait in the middle.
func (g *randomProgram) stmts(depth int, sends, waits bool) {
	for range 1 + g.IntN(3) {
		if g.pure != nil && g.IntN(4) == 0 {
			g.b.WriteString(g.one(g.pure.stmts...))
		}
		switch k := g.IntN(24); {
		case k < 2:
			g.b.WriteString("if (n == 2) { n = 0; } else { n = n + 1; } ")
		case k < 5:
			fmt.Fprintf(&g.b, "peer = %s; ", g.machine())
		case k < 6:
			fmt.Fprintf(&g.b, "ws %s (%s); ", g.one("+=", "-="), g.machine())
		case k < 11:
			fmt.Fprintf(&g.b, "announce %s, %s; ", g.one("eMark", "eDone"), g.machine())
		case k < 12:
			g.b.WriteString("if (sizeof(ws) > 0) { peer = choose(ws); } ")
		case k < 14 && waits:
			waits = false
			fmt.Fprintf(&g.b, "send this, %s, %s; receive { case eA: (r: machine) { %s } case eB: (r: machine) { %s } } ",
				g.one("eA", "eB"), g.machine(), g.received(), g.received())
		case k < 20 && depth > 0:
			fmt.Fprintf(&g.b, "if (%s) { ", g.cond())
			g.stmts(depth-1, sends, waits)
			g.b.WriteString("} else { ")
			g.stmts(depth-1, sends, waits)
			g.b.WriteString("} ")
			sends = false
		case k < 22 && depth > 0 && !sends:
			fmt.Fprintf(&g.b, "if (%s) { %s } ", g.cond(), g.one("goto S;", "goto T;", "goto T;", "goto U;", "raise halt;"))
		case k < 23 && !g.marks && g.IntN(12) == 0:
			fmt.Fprintf(&g.b, "assert %s; ", g.one("n < 2", "m != peer", "sizeof(ws) < 3", "!(m in ws)"))
		}
		if g.marks {
			fmt.Fprintf(&g.b, "at += (%[1]d + n); announce eAt, %[1]d + n; ", 3*g.mark)
			g.mark++
		}
	}
	if sends && g.IntN(8) > 0 {
		dst := g.machine()
		if g.IntN(3) == 0 {
			dst = "dst"
			g.b.WriteString("dst = this; if (sizeof(ws) > 0) { dst = choose(ws); } ")
		}
		fmt.Fprintf(&g.b, "send %s, %s, %s; ", dst, g.one("eA", "eA", "eB"), g.machine())
	}
}

func (g *randomProgram) state(name, entry string) {
	fmt.Fprintf(&g.b, "  state %s { %s\n", name, entry)
	for _, e := range []string{"eA", "eB"} {
		switch g.IntN(16) {
		case 0:
			fmt.Fprintf(&g.b, "    ignore %s;\n", e)
		case 1:
			fmt.Fprintf(&g.b, "    defer %s;\n", e)
		default:
			fmt.Fprintf(&g.b, "    on %s do (m: machine) { var dst: machine; ", e)
			g.stmts(g.depth, true, true)
			g.b.WriteString("}\n")
		}
	}
	switch {
	case !g.nulls || g.IntN(3) == 0:
	case g.IntN(3) == 0:
		fmt.Fprintf(&g.b, "    on null goto %s;\n", g.one("S", "T", "U"))
	default:
		g.b.WriteString("    on null do { var dst: machine; var m: machine; m = peer; ")
		g.stmts(g.depth, g.IntN(2) == 0, true)
		g.b.WriteString("}\n")
	}
	g.b.WriteString("  }\n")
}

// ring writes two states that go round without an event until a choice leads out; mostly not in a program with a pure
// function, where machines don't change places then.
func (g *randomProgram) ring() {
	g.state("U", fmt.Sprintf("entry { if (%s) { goto V; } goto %s; }", g.one("$", "$$", "n == 0", "peer == this", "peer in ws"), g.one("S", "T")))
	back := []string{"S", "T", "U"}
	if g.pure != nil && g.IntN(8) > 0 {
		back = back[:2]
	}
	g.state("V", fmt.Sprintf("entry { %sif (%s) { goto %s; } goto %s; }", g.one("", "announce eMark, peer; "), g.one("$", "$$"), back[len(back)-1], g.one(back...)))
}

// onceSpec sees which machines the random programs announce, not only how many.
const onceSpec = `spec Once observes eMark, eDone { var who: machine; var n: int;
  start state S { on eMark do (m: machine) { if (m == who) { n = 1; } who = m; } on eDone do (m: machine) { assert n == 0 || m == who; } } }
`

func newRandomProgram(seed uint64) string {
	g := &randomProgram{picker: picker{rand.New(rand.NewPCG(seed, 0))}, depth: 2} //nolint:gosec // a test's programs
	g.b.WriteString(`event eA: machine; event eB: machine; event eMark: machine; event eDone: machine; event eStart: (boss: machine, ws: set[machine]);
spec Live observes eMark, eDone { var who: machine;
  start cold state C { on eMark do (m: machine) { who = m; goto H; } ignore eDone; }
  hot state H { on eDone do (m: machine) { if (m == who) { goto C; } } ignore eMark; } }
spec Any observes eMark, eDone {
  start cold state C { on eMark goto H; ignore eDone; }
  hot state H { on eDone goto C; ignore eMark; } }
` + onceSpec)
	if g.IntN(3) == 0 {
		g.pure = &randomPures[g.IntN(len(randomPures))]
		g.b.WriteString(g.one(g.pure.decl...))
	}
	g.b.WriteString("machine W { var n: int; var peer: machine; var boss: machine; var ws: set[machine];\n  start state I { defer eA, eB; on eStart do (s: (boss: machine, ws: set[machine])) { boss = s.boss; peer = s.boss; ")
	g.b.WriteString(g.one("", "ws = s.ws; ", "ws = s.ws; "))
	g.b.WriteString("goto S; } }\n")
	g.state("S", "")
	g.state("T", g.one("", "", "entry { if (n == 2) { n = 0; } else { n = n + 1; } }", "entry { announce eDone, this; }"))
	g.ring()
	copies := 2 + g.IntN(2)
	g.b.WriteString("}\nmachine Main { var n: int; var peer: machine; var boss: machine; var ws: set[machine];\n  start state I { entry { var i: int; var all: set[machine]; var dst: machine; boss = this; peer = this;\n    ")
	fmt.Fprintf(&g.b, "while (i < %d) { dst = new W(); all += (dst); i = i + 1; } ", copies)
	g.b.WriteString(g.one("ws = all; ", "peer = dst; ", "ws = all; peer = dst; "))
	fmt.Fprintf(&g.b, "\n    while (sizeof(all) > 0) { dst = choose(all); all -= (dst); send dst, eStart, (boss = this, ws = %s); ", g.one("ws", "all"))
	g.b.WriteString(g.one("", "", "send dst, eA, this; "))
	g.b.WriteString("}\n    ")
	fmt.Fprintf(&g.b, "%ssend %s, eA, peer; goto S; } }\n", g.one("", "announce eMark, this; ", "announce eMark, dst; "), g.one("dst", "this", "peer"))
	g.state("S", "")
	g.state("T", "")
	g.ring()
	g.b.WriteString("}\ntest tcNone [main=Main]: { Main, W };\n")
	for _, s := range []string{"Live", "Any", "Once"} {
		fmt.Fprintf(&g.b, "test tc%s [main=Main]: assert %s in { Main, W };\n", s, s)
	}
	return g.b.String()
}

// newRandomWorld is a random world with an invariant to look for.
func newRandomWorld(seed uint64) string {
	g := randomWorld(seed, 2, false)
	fmt.Fprintf(&g.b, "invariant few: forall (w: W) :: %s;\nProof { prove few; prove default; }\n", g.one("w.n < 2", "sizeof(w.ws) < 2", "w.peer == w || w.n < 2", "true"))
	return g.b.String()
}

// driver keeps the copies of a marked world busy. Nothing asserts there: a run comes to points in a step that fails, but
// verify only speaks of the states after a step.
const driver = `event eAt: int; event eTick; machine D { var w: machine; var v: machine;
  start state S { entry { send this, eTick; } on eTick do { if ($) { send w, eA, v; } else { send w, eB, v; } send this, eTick; } } }
`

// randomWorld is for verify: copies that start knowing themselves and at most one other, so of few initial states.
func randomWorld(seed uint64, depth int, marks bool) *randomProgram {
	g := &randomProgram{picker: picker{rand.New(rand.NewPCG(seed, 2))}, depth: depth, marks: marks, nulls: seed%3 == 0} //nolint:gosec // a test's programs
	g.b.WriteString("event eA: machine; event eB: machine; event eMark: machine; event eDone: machine;\n")
	once := ""
	if !marks {
		g.b.WriteString(onceSpec)
		once = "init-condition Once.n == 0 && Once.who == null;\n"
		if g.IntN(4) > 0 {
			g.pure = &randomPures[g.IntN(len(randomPures))]
			g.b.WriteString(g.one(g.pure.decl...))
		}
	}
	at, none := "", ""
	if marks {
		g.b.WriteString(driver)
		at, none = " var at: set[int];", " && w.at == default(set[int]);\ninit-condition forall (d: D) :: d.w is W && d.v is W"
	}
	fmt.Fprintf(&g.b, "machine W { var n: int; var peer: machine; var boss: machine; var ws: set[machine];%s\n  start state I { entry { %ssend %s, eA, %s; goto S; } }\n", at,
		g.one("", "announce eMark, this; ", "ws += (boss); "), g.one("this", "peer", "boss"), g.one("this", "peer", "boss"))
	g.state("S", "")
	g.state("T", g.one("", "", "entry { if (n == 2) { n = 0; } else { n = n + 1; } }", "entry { announce eDone, this; }"))
	g.ring()
	g.b.WriteString("}\n")
	g.inits = g.b.Len()
	fmt.Fprintf(&g.b, "%sinit-condition forall (w: W) :: w.n == 0 && w.peer == w && w.boss is W && w.ws == default(set[machine])%s;\n", once, none)
	if g.own = g.IntN(2) == 1; g.own {
		g.b.WriteString("init-condition forall (a: W) :: a.boss == a;\n")
	} else {
		g.b.WriteString("init-condition forall (a: W, b: W) :: a.boss == b.boss;\n")
	}
	return g
}

// TestVerifySymmetryRandom: on random worlds, verify's search finds the same with one state per renaming as with all.
func TestVerifySymmetryRandom(t *testing.T) {
	var said, small, big int
	for i := range *randomPrograms / 4 {
		seed := *randomFrom + uint64(i) //nolint:gosec // a count
		src := newRandomWorld(seed)
		var found [2]string
		var states [2]int
		decided := true
		for k, mode := range []p.SymmetryMode{p.SymmetryOff, p.SymmetryOn} {
			prog, err := parse(t, src)
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, src)
			}
			res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 1, Machines: 2 + i%2, Messages: 1,
				SearchTimeout: 2 * time.Second, Explore: 20000, Initial: 100, Symmetry: mode})
			if err != nil {
				t.Fatalf("seed %d: %v\n%s", seed, err, src)
			}
			var what []string
			for _, c := range res.Counterexamples {
				if c.Induction == "" && c.Broken {
					what = append(what, c.What)
				}
			}
			slices.Sort(what)
			found[k], states[k] = strings.Join(slices.Compact(what), ", "), res.Search.Explored
			decided = decided && len(res.Search.Unexplored) == 0
		}
		if !decided {
			continue
		}
		if said++; found[0] != found[1] {
			t.Fatalf("seed %d: found %q, up to renaming %q\n%s", seed, found[0], found[1], src)
		}
		small, big = small+states[1], big+states[0]
	}
	t.Logf("%d worlds decided; %d states instead of %d", said, small, big)
}

// TestRandomVerdicts: on random programs, the search with the reductions finds a bug when the one without them does, or
// when random schedules do, and no other.
func TestRandomVerdicts(t *testing.T) {
	var said, bugs, small, big int
	for i := range *randomPrograms {
		seed := *randomFrom + uint64(i) //nolint:gosec // a count
		src := newRandomProgram(seed)
		prog, err := parse(t, src)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		for _, tc := range prog.Tests {
			o := p.Options{Exhaustive: true, MaxSteps: 1000, Workers: 1 + i%2*3, Timeout: 300 * time.Millisecond}
			with := prog.Check(t.Context(), tc, o)
			o.NoReduce = true
			without := prog.Check(t.Context(), tc, o)
			random := prog.Check(t.Context(), tc, p.Options{Schedules: 30, MaxSteps: 300, Workers: 1})
			proves := func(r p.Result) bool { return r.Bug == nil && r.Complete && r.Cut == 0 }
			if random.Bug != nil && (strings.Contains(random.Bug.Msg, " steps in hot state") || strings.Contains(random.Bug.Msg, "infinite loop?")) {
				random.Bug = nil // a guess, from a long run
			}
			if with.Bug != nil && proves(without) || proves(with) && (without.Bug != nil || random.Bug != nil) {
				t.Errorf("seed %d, %s: with the reductions %+v, without %+v, at random %+v\n%s", seed, tc.Name, with.Bug, without.Bug, random.Bug, src)
			}
			if with.Bug != nil || proves(with) {
				said++
			}
			if with.Bug != nil {
				bugs++
			} else if proves(with) && proves(without) {
				small, big = small+with.States, big+without.States
			}
		}
		if t.Failed() {
			break
		}
	}
	t.Logf("%d verdicts, %d of them bugs; %d states instead of %d", said, bugs, small, big)
}
