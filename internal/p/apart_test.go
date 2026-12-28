package p_test

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

func program(t *testing.T, src string) *p.Program {
	t.Helper()
	prog, err := parse(t, src)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	return prog
}

// TestApart: a step with an effect stands for the other machines' steps only where none of theirs can meet it. Each
// program's bug needs another machine to go before A, the first to be tried.
func TestApart(t *testing.T) {
	t.Parallel()
	const events = `event eGo: machine; event eA; event eB; event eX; event eMe: machine; event eTick; event eNoop;
`
	const a = `
machine A { start state S { on eGo do (c: machine) { send c, eA; } } }`
	const c = `
machine C { var n: int; start state S { on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }`
	const b = `
machine B { start state S { entry (c: machine) { send c, eB; } } }`
	const main = `
machine Main { start state S { entry { var a: machine; var c: machine; a = new A(); c = new C(); send a, eGo, c; new B(c); } } }
test tc [main=Main]: { Main, A, B, C };`
	const spec = `
spec Order observes eA, eB { var n: int; start state S { on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }`
	const sink = `
machine C { start state S { ignore eA, eB; } }`
	const telling = `
machine Main { start state S { entry { var a: machine; a = new A(); send a, eGo, new C(); new B(new C()); } } }
test tc [main=Main]: assert Order in { Main, A, B, C`
	const forever = `
machine B { start state S { entry (c: machine) { send c, eB; assert false, "found"; } } }` + sink
	for _, tt := range []struct{ name, src string }{
		{"another sends to the same machine", a + b + c + main},
		{"another does in a function it calls", a + c + main + `
fun tell(c: machine) { send c, eB; }
machine B { start state S { entry (c: machine) { tell(c); } } }`},
		{"another does in a state it goes to", a + c + main + `
machine B { var c: machine; start state S { entry (x: machine) { c = x; send this, eX; } on eX goto T; } state T { entry { send c, eB; } } }`},
		{"another does as it leaves a state", a + c + main + `
machine B { var c: machine; start state S { entry (x: machine) { c = x; send this, eX; } exit { send c, eB; } on eX goto T; } state T { } }`},
		{"another does with an event it raises", a + c + main + `
machine B { var c: machine; start state S { entry (x: machine) { c = x; raise eX; } on eX do { send c, eB; } } }`},
		{"another does in a receive", a + c + main + `
machine B { start state S { entry (c: machine) { send this, eX; receive { case eX: { send c, eB; } } } } }`},
		{"another does in what it calls in a receive", a + c + main + `
fun tell(c: machine) { receive { case eX: { send c, eB; } } }
machine B { start state S { entry (c: machine) { send this, eX; tell(c); } } }`},
		{"a machine another creates does", a + c + strings.Replace(main, "{ Main, A", "{ Main, W, A", 1) + `
machine B { start state S { entry (c: machine) { new W(c); } } }
machine W { start state S { entry (c: machine) { send c, eB; } } }`},
		{"another gets the name in an event that waits", a + c + `
machine B { start state S { on eMe do (c: machine) { send c, eB; } } }
machine Main { start state S { entry { var a: machine; var b: machine; var c: machine; a = new A(); b = new B(); c = new C();
  send b, eMe, c; send a, eGo, c; } } }
test tc [main=Main]: { Main, A, B, C };`},
		{"the machine gives its name to another", a + `
machine B { start state S { on eMe do (c: machine) { send c, eB; } } }
machine C { var n: int; start state S { on eGo do (b: machine) { send b, eMe, this; } on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }
machine Main { start state S { entry { var a: machine; var c: machine; a = new A(); c = new C(); send c, eGo, new B(); send a, eGo, c; } } }
test tc [main=Main]: { Main, A, B, C };`},
		{"the machine gives its name on in what it tells a spec", a + `
fun give(c: machine, b: machine): machine { send b, eMe, c; return c; }
machine B { start state S { on eMe do (c: machine) { send c, eB; } } }
machine C { var n: int; start state S { on eGo do (b: machine) { announce eMe, give(this, b); } on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }
machine Main { start state S { entry { var a: machine; var c: machine; a = new A(); c = new C(); send c, eGo, new B(); send a, eGo, c; } } }
test tc [main=Main]: { Main, A, B, C };`},
		{"the machine gives its name to one it creates in what it tells a spec", a + b + `
machine C { var n: int; start state S { on eTick do { announce eMe, new B(this); } on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }
machine Main { start state S { entry { var a: machine; var c: machine; a = new A(); c = new C(); send c, eTick; send a, eGo, c; } } }
test tc [main=Main]: { Main, A, B, C };`},
		{"the machine gives its name on in an assert's message", a + `
fun give(c: machine, b: machine): string { send b, eMe, c; receive { case eA: { } case eB: { assert false, "found"; } }
  send c, halt; receive { case eNoop: { } } return ""; }
machine B { start state S { ignore eX; on eMe do (c: machine) { send c, eB; } } }
machine C { start state S { on eGo do (b: machine) { send b, eX; assert false, give(this, b); } } }
machine Main { start state S { entry { var a: machine; var c: machine; a = new A(); c = new C(); send c, eGo, new B(); send a, eGo, c; } } }
test tc [main=Main]: { Main, A, B, C };`},
		{"a table gives its name", a + c + `
pure one(): C; init-condition one() is C;
machine B { start state S { entry { send one(), eB; } } }
machine Main { start state S { entry { var a: machine; var c: machine; a = new A(); c = new C(); send a, eGo, c; new B(); } } }
test tc [main=Main]: { Main, A, B, C };`},
		{"the machine takes the null event", a + b + `
machine C { start state S { ignore eA, eB; on null goto T; } state T { ignore eB; on eA do { assert false, "found"; } } }` + main},
		{"the machine sends to itself", a + `
machine B { start state S { entry (c: machine) { } } }
machine C { var n: int; start state S { entry { send this, eX; } on eX do { send this, eB; } on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }` + main},
		{"the machine sends to itself by name", a + `
machine B { start state S { entry (c: machine) { } } }
machine C { var n: int; var me: machine; start state S { entry { me = this; send this, eX; } on eX do { send me, eB; }
  on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }` + main},
		{"another sends to one that sends to itself", b + `
machine A { var n: int; start state S { on eGo do (c: machine) { send this, eA; } on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }
machine Main { start state S { entry { var a: machine; a = new A(); send a, eGo, a; new B(a); } } }
test tc [main=Main]: { Main, A, B };`},
		{"another tells the same spec", spec + a + b + sink + telling + ` };`},
		{"another announces to the same spec", spec + a + sink + telling + ` };
machine B { start state S { entry (c: machine) { announce eB; } } }`},
		{"another announces an event from a variable", spec + a + sink + telling + ` };
machine B { start state S { entry (c: machine) { var e: event; e = eB; announce e; } } }`},
		{"another tells the spec that the rest of the step does", spec + sink + telling + ` };
scenario Tick observes eTick { start state S { on eTick goto T; } cold state T { ignore eTick; } }
machine A { start state S { on eGo do { announce eTick; if ($) { goto T; } goto T; } } state T { entry { announce eA; } } }
machine B { start state S { entry (c: machine) { announce eB; } } }`},
		{"a machine another creates tells the same spec", spec + a + sink + telling + `, W };
machine B { start state S { entry (c: machine) { new W(); } } }
machine W { start state S { entry { announce eB; } } }`},
		{"a machine the test binds to the name another creates tells the same spec", spec + a + sink + telling + `, V -> W };
machine B { start state S { entry (c: machine) { new W(); } } }
machine W { start state S { } }
machine V { start state S { entry { announce eB; } } }`},
		{"another creates a machine too", sink + `
machine A { start state S { on eGo do (c: machine) { new C(); } } }
machine B { start state S { entry (c: machine) { var x: machine; x = new C(); assert format("{0}", x) != "C(5)", "found"; } } }` + main},
		{"only one way through the step is apart", b + `
machine A { start state S { on eGo do (c: machine) { if ($) { send c, eA; } else { send this, eX; } } ignore eX; } }
machine C { var n: int; start state S { on eB do { n = 1; } on eA do { assert n == 0, "found"; } } }` + main},
		{"the steps go round for ever", `
machine A { start state S { on eGo do (d: machine) { send d, eGo, this; } } }
machine D { start state S { on eGo do (a: machine) { send a, eGo, this; } } }
machine Main { start state S { entry { var a: machine; a = new A(); send a, eGo, new D(); new B(new C()); } } }
test tc [main=Main]: { Main, A, B, C, D };` + forever},
		{"one alone goes round for ever", `
machine A { start state S { on eGo do (c: machine) { send this, eGo, c; } } }` + forever + main},
		{"two ways go round for ever, through one state", `
machine A { start state S { on eGo do (d: machine) { send this, eNoop; while (true) { if ($) { send d, eNoop; } else { send d, eNoop; } } } ignore eNoop; } }
machine D { start state S { ignore eNoop; } }
machine Main { start state S { entry { var a: machine; a = new A(); send a, eGo, new D(); new B(new C()); } } }
test tc [main=Main]: { Main, A, B, C, D };` + forever},
		{"the last to be tried comes after a pair that goes round for ever", a + b + c + `
machine D { var o: machine; start state S { on eMe do (m: machine) { o = m; } on eTick do { send o, eTick; } } }
machine Main { start state S { entry { var a: machine; var c: machine; var i: int; var x: machine; var y: machine;
  a = new A(); c = new C(); send a, eGo, c;
  while (i < 2) { x = new D(); y = new D(); send x, eMe, y; send y, eMe, x; send x, eTick; i = i + 1; } new B(c); } } }
test tc [main=Main]: { Main, A, B, C, D };`},
		{"a local step closes the round", `
machine A { start state S { on eGo do (c: machine) { send this, eNoop; send this, eGo, c; } on eNoop do { } } }` + forever + main},
		{"two local steps close the round", `
machine A { start state S { on eGo do (c: machine) { send this, eNoop; send this, eTick; send this, eGo, c; } on eNoop do { } on eTick do { } } }` +
			forever + main},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			prog := program(t, events+tt.src)
			for _, workers := range []int{1, 4} {
				if got := bothWays(t, prog, prog.Tests[0], p.Options{Workers: workers}); got.Bug == nil || !strings.Contains(got.Bug.Msg, "found") {
					t.Errorf("%d workers: %+v, want the bug", workers, got.Bug)
				}
			}
		})
	}
}

// inside is a machine's name in a foreign value.
type inside struct{ p.MachineV }

func (v inside) Clone() p.ForeignValue           { return v }
func (v inside) Equal(other p.ForeignValue) bool { return v == other }
func (v inside) Key() string                     { return v.String() }

// TestApartForeign: a machine may know another by a foreign value.
func TestApartForeign(t *testing.T) {
	t.Parallel()
	prog := program(t, `type T; event eGo: machine; event eHide: T; event eA; event eB;
fun Hide(m: machine): T; fun Show(v: T): machine;
machine A { start state S { on eGo do (c: machine) { send c, eA; } } }
machine B { start state S { on eHide do (v: T) { send Show(v), eB; } } }
machine C { var n: int; start state S { on eA do { n = 1; } on eB do { assert n == 1, "found"; } } }
machine Main { start state S { entry { var a: machine; var c: machine; a = new A(); c = new C(); send a, eGo, c; send new B(), eHide, Hide(c); } } }
test tc [main=Main]: { Main, A, B, C };`)
	prog.Foreign("Hide", func(_ *p.Call, args []p.Value) p.Value { return p.ForeignV{Type: "T", X: inside{args[0].(p.MachineV)}} })
	prog.Foreign("Show", func(_ *p.Call, args []p.Value) p.Value { return args[0].(p.ForeignV).X.(inside).MachineV })
	if got := bothWays(t, prog, prog.Tests[0], p.Options{Workers: 1}); got.Bug == nil {
		t.Errorf("%d states, no bug", got.States)
	}
}

// TestApartScenario: a scenario is told of the orders of what it observes, too.
func TestApartScenario(t *testing.T) {
	t.Parallel()
	prog := program(t, `event eGo; event eA; event eB;
scenario Late observes eA, eB { start state S { ignore eA; on eB goto T; } state T { ignore eB; on eA goto U; } cold state U { ignore eA, eB; } }
machine A { start state S { on eGo do { announce eA; } } }
machine B { start state S { on eGo do { announce eB; } } }
machine Main { start state S { entry { var a: machine; var b: machine; a = new A(); b = new B(); send a, eGo; send b, eGo; } } }
test tc [main=Main]: { Main, A, B };`)
	if got := bothWays(t, prog, prog.Tests[0], p.Options{Workers: 1}); got.Bug != nil || got.Coverage[0].Satisfied == 0 {
		t.Errorf("bug %+v, scenarios %+v; want eB first in some schedule", got.Bug, got.Coverage)
	}
}

// TestApartCounts: machines that each talk to few take their steps in one order, not in all.
func TestApartCounts(t *testing.T) {
	t.Parallel()
	for _, tt := range []struct {
		name string
		most int
		src  string
	}{
		{"pairs", 110, `event eAsk: machine; event eTell;
machine Server { start state S { on eAsk do (c: machine) { send c, eTell; } } }
machine Client { var left: int; var s: machine;
  start state S { entry { s = new Server(); left = 3; send s, eAsk, this; } on eTell do { left = left - 1; if (left > 0) { send s, eAsk, this; } } } }
machine Main { start state S { entry { var i: int; while (i < 3) { new Client(); i = i + 1; } } } }
test tc [main=Main]: { Main, Client, Server };`},
		{"a name told to a spec, printed and compared isn't given away", 80, `event eInit: machine; event eBall; event eTold: machine;
machine Player { var other: machine; var left: int;
  start state S { on eInit do (m: machine) { other = m; left = 3; }
    on eBall do { announce eTold, this; print format("{0} has it", this); if (other != this) { left = left - 1; } if (left > 0) { send other, eBall; } } } }
machine Main { start state S { entry { var i: int; var a: machine; var b: machine;
  while (i < 3) { a = new Player(); b = new Player(); send a, eInit, b; send b, eInit, a; send a, eBall; i = i + 1; } } } }
test tc [main=Main]: { Main, Player };`},
		// whom a machine sends to is learned by the place it was in, and here a later machine sent to itself from there
		{"one sends to itself where one that isn't there yet did", 40, `event eGo; event eX; event eMark;
spec Marks observes eMark { start state S { ignore eMark; } }
machine N { start state S { entry { announce eMark; } } }
machine A { start state S { on eGo do { send this, eX; announce eMark; } on eX do { } } }
machine B { start state S { on eGo do { send this, eX; } on eX do { announce eMark; } } }
machine Main { start state S { entry { var a: machine; a = new B(); send a, eGo; if ($) { } else { new N(); } a = new A(); send a, eGo; } } }
test tc [main=Main]: assert Marks in { Main, N, A, B };`},
		{"a table names one that isn't there in a world with fewer machines", 20, `event eB;
pure one(): C; init-condition one() is C;
machine C { start state S { ignore eB; } }
machine B { start state S { entry { send one(), eB; } } }
machine N { start state S { } }
machine Main { start state S { entry { new B(); new B(); if ($) { } else { new N(); } new C(); } } }
test tc [main=Main]: { Main, B, C, N };`},
	} {
		prog := program(t, tt.src)
		if got := bothWays(t, prog, prog.Tests[0], p.Options{Workers: 1}); got.Bug != nil || !got.Complete || got.States > tt.most {
			t.Errorf("%s: %d states, bug %+v, complete %v; want at most %d and a proof", tt.name, got.States, got.Bug, got.Complete, tt.most)
		}
	}
}

// randomTalk writes small programs of machines that mostly send to one other and hold few names, so that many steps are
// apart: in pairs and rings, for ever or not, passing names on, taking null events, creating, telling a spec and a scenario.
type randomTalk struct {
	picker
	b     strings.Builder
	kinds []string
}

func (g *randomTalk) name() string { return g.one("p", "p", "p", "q", "m", "this") }

func (g *randomTalk) event() string { return g.one("eA", "eA", "eB", "eC") }

func (g *randomTalk) assertion() string {
	return "assert " + g.one("n < 2", "n != 1", "n == 0", "n > 0", "m == p", "p != q", "m != q", "!was") + "; "
}

// act writes what a handler does; it sends at most once where sends, so that the messages under way don't grow.
func (g *randomTalk) act(depth int, sends bool) {
	for range 1 + g.IntN(3) {
		switch k := g.IntN(24); {
		case k < 5:
			g.b.WriteString("if (n == 2) { n = 0; } else { n = n + 1; } ")
		case k < 7:
			fmt.Fprintf(&g.b, "%s = %s; ", g.one("p", "q"), g.name())
		case k < 8:
			g.b.WriteString("was = !was; ")
		case k < 11 && depth > 0:
			fmt.Fprintf(&g.b, "if (%s) { ", g.one("$", "n == 0", "n == 2", "was", "m == p", "q == this"))
			g.act(depth-1, sends)
			g.b.WriteString("} else { ")
			g.act(depth-1, sends)
			g.b.WriteString("} ")
			sends = false
		case k < 13:
			g.b.WriteString(g.assertion())
		case k < 14:
			fmt.Fprintf(&g.b, "announce %s; ", g.one("eMark", "eDone"))
		case k < 15 && depth > 0:
			fmt.Fprintf(&g.b, "if (!made) { made = true; new L((p = %s, n = %d)); } ", g.name(), g.IntN(3))
		case k < 17 && depth > 0 && !sends:
			g.b.WriteString(g.one("goto S;", "goto T;", "goto T;", "raise halt;"))
			g.b.WriteString(" ")
			return
		}
	}
	if sends && g.IntN(6) > 0 {
		if g.IntN(5) == 0 {
			fmt.Fprintf(&g.b, g.one("q = pass(%s, %s); ", "announce eTold, pass(%s, %s); ", "raise eTold, pass(%s, %s); "), g.name(), g.name())
			return
		}
		fmt.Fprintf(&g.b, "send %s, %s, %s; ", g.name(), g.event(), g.name())
		if g.IntN(4) == 0 {
			g.b.WriteString(g.one("n = 0; ", "goto T; ", "goto S; ", g.assertion()))
		}
	}
}

func (g *randomTalk) state(name string) {
	fmt.Fprintf(&g.b, "  state %s {\n", name)
	if g.IntN(3) == 0 {
		fmt.Fprintf(&g.b, "    entry { %s }\n", g.one("n = 0;", "was = !was;", "announce eMark;", "if (n == 2) { n = 0; }"))
	}
	if g.IntN(8) == 0 {
		g.b.WriteString("    exit { was = false; }\n")
	}
	switch g.IntN(10) {
	case 0:
		fmt.Fprintf(&g.b, "    on null goto %s;\n", g.one("S", "T"))
	case 1:
		fmt.Fprintf(&g.b, "    on null do { if (!was) { was = true; %s } }\n", g.one("", "send p, eC, this;", "send this, eA, q;", "n = 0;"))
	}
	fmt.Fprintf(&g.b, "    on eTold do (m: machine) { %s }\n", g.one("", "p = m;", "q = m;"))
	for _, e := range []string{"eA", "eB", "eC"} {
		switch g.IntN(12) {
		case 0, 1:
			fmt.Fprintf(&g.b, "    ignore %s;\n", e)
		case 2:
			fmt.Fprintf(&g.b, "    defer %s;\n", e)
		default:
			fmt.Fprintf(&g.b, "    on %s do (m: machine) { ", e)
			g.act(2, true)
			g.b.WriteString("}\n")
		}
	}
	g.b.WriteString("  }\n")
}

func newRandomTalk(seed uint64) string {
	g := &randomTalk{picker: picker{rand.New(rand.NewPCG(seed, 3))}, kinds: []string{"A", "B", "C"}} //nolint:gosec // a test's programs
	g.b.WriteString(`event eInit: (p: machine, q: machine); event eA: machine; event eB: machine; event eC: machine; event eTold: machine; event eMark; event eDone;
fun pass(p: machine, m: machine): machine { send p, eC, m; return m; }
`)
	seen := g.one("eMark, eDone", "eMark, eC", "eMark, eA")
	last := strings.Fields(seen)[1]
	fmt.Fprintf(&g.b, "spec Order observes %s { var n: int; start state S { on eMark do { n = 1; } on %s do { assert n == %d; n = 0; } } }\n", seen, last, g.IntN(2))
	fmt.Fprintf(&g.b, "scenario Some observes %s { start state S { on eMark goto T; ignore %s; } state T { on %s goto U; ignore eMark; } cold state U { ignore eMark, %s; } }\n", seen, last, last, last)
	for _, k := range g.kinds {
		fmt.Fprintf(&g.b, "machine %s { var n: int; var p: machine; var q: machine; var was: bool; var made: bool;\n  start state I { defer eA, eB, eC; on eInit do (s: (p: machine, q: machine)) { p = s.p; q = s.q; %sgoto %s; } }\n",
			k, g.one("", "", "send p, eA, this; ", "send p, eB, q; "), g.one("S", "S", "T"))
		g.state("S")
		g.state("T")
		g.b.WriteString("}\n")
	}
	g.b.WriteString("machine L { start state S { entry (s: (p: machine, n: int)) { if (s.n > 0) { send s.p, eC, " + g.one("this", "s.p") + "; } " + g.one("", "announce eDone; ", "raise halt; ") + "} ignore eA, eB, eC; } }\n")
	n := 2 + g.IntN(3)
	g.b.WriteString("machine Main { start state S { entry { var a: seq[machine]; ")
	for i := range n {
		fmt.Fprintf(&g.b, "a += (%d, new %s()); ", i, g.kinds[(i+g.IntN(2))%3])
	}
	pairs := g.IntN(2) == 0
	for i := range n {
		to := (i + 1) % n
		if pairs {
			to = min(i^1, n-1)
		}
		other := i
		if g.IntN(3) == 0 {
			other = g.IntN(n)
		}
		fmt.Fprintf(&g.b, "send a[%d], eInit, (p = a[%d], q = a[%d]); ", i, to, other)
	}
	if g.IntN(2) == 0 {
		fmt.Fprintf(&g.b, "send a[%d], eA, a[%d]; ", g.IntN(n), g.IntN(n))
	}
	g.b.WriteString("} } }\ntest tcNone [main=Main]: { Main, A, B, C, L };\ntest tcOrder [main=Main]: assert Order in { Main, A, B, C, L };\n")
	return g.b.String()
}

// TestApartRandom: on random programs, the steps left out change no verdict, no scenario and no part of the code reached.
func TestApartRandom(t *testing.T) {
	var said, bugs, small, big int
	for i := range *randomPrograms {
		seed := *randomFrom + uint64(i) //nolint:gosec // a count
		src := newRandomTalk(seed)
		prog := program(t, src)
		for _, tc := range prog.Tests {
			o := p.Options{Exhaustive: true, Activity: true, MaxSteps: 1000, Workers: 1 + i%2*3, Timeout: 300 * time.Millisecond}
			if i%4 == 0 {
				o = p.Sharing(o)
			}
			with := prog.Check(t.Context(), tc, o)
			o.NoReduce = true
			without := prog.Check(t.Context(), tc, o)
			if with.Bug != nil && without.Proven() || with.Proven() && without.Bug != nil {
				t.Errorf("seed %d, %s: with the reductions %+v, without %+v\n%s", seed, tc.Name, with.Bug, without.Bug, src)
			}
			switch {
			case with.Bug != nil:
				bugs++
			case with.Proven() && without.Proven():
				small, big = small+with.States, big+without.States
				if a, b := reached(with), reached(without); a != b {
					t.Errorf("seed %d, %s: reached with the reductions\n%s\nwithout\n%s\n%s", seed, tc.Name, a, b, src)
				}
			}
			if with.Bug != nil || with.Proven() {
				said++
			}
		}
		if t.Failed() {
			break
		}
	}
	t.Logf("%d verdicts, %d of them bugs; %d states instead of %d", said, bugs, small, big)
}

// reached is which scenarios and parts of the code r's schedules reached.
func reached(r p.Result) string {
	var b strings.Builder
	for _, c := range r.Coverage {
		fmt.Fprintf(&b, "%s %v\n", c.Scenario, c.Satisfied > 0)
	}
	for _, m := range r.Activity {
		fmt.Fprintf(&b, "%s %v\n", m.Machine, m.Created > 0)
		for _, s := range m.States {
			fmt.Fprintf(&b, "  %s %v", s.State, s.Entered > 0)
			for _, h := range s.Handlers {
				fmt.Fprintf(&b, " %s %v", h.Events, h.Ran > 0)
			}
			b.WriteString("\n")
		}
	}
	return b.String()
}
