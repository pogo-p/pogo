package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
)

// chosen is a program whose v is 1 in some schedules and 2 in the others, then what body does with it, waiting in the
// middle of a step at each WAIT.
func chosen(ones, body string) string {
	body = strings.ReplaceAll(body, "WAIT", "send this, eNext; send this, eNext;")
	return fmt.Sprintf(`event eGo; event eNext; event eLast; event eSet: int;
machine Main { var v: int; var u: int; var w: int; var t: (a: int, b: int); var q: seq[int]; var m: map[int, int]; var s: set[int];
  start state S { defer eNext, eLast;
    entry { q += (0, 0); m[1] = 0; m[3] = 0; if ($) { v = %s; } else { v = 2; } t.b = v; send this, eGo; send this, eLast; }
    %s`, ones, body)
}

// TestDeadStillRead: whichever way a variable is read later, states that differ in it stay apart, so both of its values
// reach the check: CHECK fails for one, then for the other (@).
func TestDeadStillRead(t *testing.T) {
	const check = "assert v != @;"
	for name, body := range map[string]string{
		"the next event":                `on eGo do { CHECK } } }`,
		"an event later":                `on eGo goto T; } state T { on eLast do { CHECK } } }`,
		"the null event":                `on eGo goto T; } state T { defer eLast; on null do { CHECK goto U; } } state U { ignore eLast; } }`,
		"the next state's entry":        `on eGo goto T; } state T { ignore eLast; entry { CHECK } } }`,
		"a with function":               `on eGo goto T with { CHECK } } state T { ignore eLast; } }`,
		"an exit":                       `on eGo goto T; exit { CHECK } } state T { ignore eLast; } }`,
		"an exit of a goto":             `on eGo goto T; } state T { entry { goto U; } exit { CHECK } } state U { ignore eLast; } }`,
		"a function":                    `on eGo do { f(); v = 0; } } fun f() { g(); } fun g() { CHECK } }`,
		"a condition":                   `on eGo do { if (v == @) { assert false; } } } }`,
		"one branch":                    `on eGo do { if (u == 0) { CHECK } else { v = 0; } } } }`,
		"after one branch":              `on eGo do { if (u == 1) { v = 0; } CHECK } } }`,
		"where a function goes":         `on eGo do { g(); v = 0; } } fun g() { goto T; } state T { ignore eLast; entry { CHECK } } }`,
		"an event raised":               `on eGo goto T; } state T { ignore eLast; entry { if (u == 0) { raise eNext; } v = 0; } on eNext do { CHECK } } }`,
		"an event a function raises":    `on eGo goto T; } fun r() { raise eNext; } state T { ignore eLast; entry { r(); v = 0; } on eNext do { CHECK } } }`,
		"after a return":                `on eGo goto T; } state T { entry { if (u == 0) { return; } v = 0; } on eLast do { CHECK } } }`,
		"a receive's case":              `on eGo do { receive { case eLast: { CHECK } } v = 0; } } }`,
		"after a receive":               `on eGo do { receive { case eLast: { } } CHECK } } }`,
		"a receive in a function":       `on eGo do { f(); v = 0; } } fun f() { receive { case eLast: { CHECK } } } }`,
		"after a case that returns":     `on eGo goto T; } state T { entry { receive { case eLast: { return; } } v = 0; } on eNext do { CHECK } on null do { CHECK goto U; } } state U { } }`,
		"after a case that breaks":      `on eGo goto T; } state T { entry { receive { case eLast: { break; } } v = 0; } on eNext do { CHECK } on null do { CHECK goto U; } } state U { } }`,
		"a goto away, declared before":  `on eGo goto U; } state T { ignore eLast; entry { CHECK } } state U { entry { goto T; } } }`,
		"an entry that then sets it":    `on eGo do { if ($) { u = 0; } goto T; } } state T { ignore eLast; entry { CHECK v = 0; } } }`,
		"three times round, by others":  `on eGo do { var i: int; u = 0; w = 0; while (i < 3) { if (i == 2) { assert u != @; } u = w; w = v; i = i + 1; } } } }`,
		"after a break":                 `on eGo do { while (true) { if (u == 0) { break; } v = 0; } CHECK } } }`,
		"after a continue":              `on eGo do { while (u < 1) { u = u + 1; if (u == 1) { continue; } v = 0; } CHECK } } }`,
		"the second time round":         `on eGo do { var i: int; while (i < 2) { if (i == 1) { CHECK } i = i + 1; } } } }`,
		"after a loop over nothing":     `on eGo do { foreach (v in keys(default(map[int, int]))) { } CHECK } } }`,
		"through another variable":      `on eGo do { u = v; send this, eNext; goto T; } } state T { ignore eLast; on eNext do { assert u != @; } } }`,
		"a part, another written":       `on eGo do { t.a = 0; assert t.b != @; } } }`,
		"an index out of range":         `on eGo do { q[v - @] = 0; } } }`,
		"removing past the end":         `on eGo do { q -= (v - @); } } }`,
		"inserting past the end":        `on eGo do { q += (v - @, 0); q += (3 - v, 0); if (v != @) { q += (9, 0); } } } }`,
		"a key there already":           `on eGo do { m += (2 * (v - @) + 1, 0); } } }`,
		"a key there already, its size": `on eGo do { if (v == @) { m[2] = 0; m -= (3); } goto T; } } state T { on eLast do { m += (sizeof(m), 0); } } }`,
		"dividing for nothing":          `on eGo do { u = 10 / (v - @); } } }`,
		"dividing for a text":           `on eGo do { print format("{0}", 10 / (v - @)); } } }`,
		"a function called for nothing": `on eGo do { u = f(); } } fun f(): int { CHECK return 1; } }`,
		"what is sent":                  `on eGo do { send this, eSet, v; goto T; } } state T { ignore eLast; on eSet do (n: int) { assert n != @; } } }`,
		"what is announced": `on eGo do { announce eSet, v; } } }
spec Sees observes eSet { start state S { on eSet do (n: int) { assert n != @; } } }`,
		"a spec's": `on eGo do { announce eSet, 0; } } }
machine Sets { start state S { entry { announce eSet, choose(2) + 1; new Main(); } } }
spec Keeps observes eSet { var n: int; start state S { on eSet do (x: int) { if (x == 0) { assert n != @; } else { n = x; } } } }
test tc [main=Sets]: assert Keeps in { Main, Sets };`,
		"a spec's, by an init condition": `on eGo do { } } }
pure c(): int;
init-condition c() == Keeps.n;
machine Sets { start state S { ignore eGo; entry { announce eSet, choose(2) + 1; new Main(); goto T; } } state T { ignore eGo; entry { send this, eGo; send this, eNext; } on eNext do { assert c() != @; } } }
spec Keeps observes eSet { var n: int; start state S { on eSet do (x: int) { n = x; } } }
test tc [main=Sets]: assert Keeps in { Main, Sets };`,
		"a local, over a send":            `on eGo do { var x: int; x = v; v = 0; WAIT assert x != @; } } }`,
		"a local, over a receive":         `on eGo do { var x: int; x = v; v = 0; receive { case eLast: { } } assert x != @; } } }`,
		"a local of the caller":           `on eGo do { var x: int; x = v; v = 0; f(); assert x != @; } } fun f() { WAIT } }`,
		"a variable, by the caller":       `on eGo do { f(); CHECK } } fun f() { WAIT } }`,
		"an argument":                     `on eGo do { f(v); } } fun f(x: int) { v = 0; WAIT assert x != @; } }`,
		"what stands left of a call":      `on eGo do { assert v + f() != @; } } fun f(): int { v = 0; WAIT return 0; } }`,
		"the rest of a seq gone through":  `on eGo do { var x: int; q += (1, v); v = 0; foreach (x in q) { q = default(seq[int]); WAIT assert x != @; } } } }`,
		"the rest of a set gone through":  `on eGo do { var x: int; s += (0); s += (v); v = 0; foreach (x in s) { s = default(set[int]); WAIT assert x != @; } } } }`,
		"what a send carries":             `on eGo do { send this, eNext; send this, eSet, v; } on eSet do (x: int) { assert x != @; } } }`,
		"what a send carries, in a state": `on eGo do { goto T; } exit { send this, eNext; send this, eSet, v; } } state T { ignore eNext, eLast; on eSet do (x: int) { assert x != @; } } }`,
		"what a new machine gets":         `on eGo do { send this, eNext; new Kid(v); } } } machine Kid { start state S { entry (x: int) { assert x != @; } } }`,
		"what an announce carries": `on eGo do { send this, eNext; announce eSet, v; } } }
spec Sees observes eSet { start state S { on eSet do (n: int) { assert n != @; } } }`,
		"whom a send is to": `on eGo do { var a: machine; var b: machine; a = new One(); b = new Two(); if (v == 1) { b = a; } v = 0; send this, eNext; send b, eSet, 0; } } }
machine One { start state S { on eSet do (n: int) { assert 1 != @; } } } machine Two { start state S { on eSet do (n: int) { assert 2 != @; } } }`,
		"which event a send is": `on eGo do { var e: event; e = eOne; if (v == 2) { e = eTwo; } v = 0; send this, eNext; send this, e; } on eOne do { assert 1 != @; } on eTwo do { assert 2 != @; } } }
event eOne; event eTwo;`,
		"a goto's payload, over the exit":  `on eGo do { goto T, v; } exit { v = 0; WAIT } } state T { ignore eNext, eLast; entry (x: int) { assert x != @; } } }`,
		"where a goto goes, over the exit": `on eGo do { if (v == 1) { goto T; } goto U; } exit { v = 0; WAIT } } state T { ignore eNext, eLast; entry { assert 1 != @; } } state U { ignore eNext, eLast; entry { assert 2 != @; } } }`,
		"a with function, over the exit": `on eGo do { if (v == 1) { raise eOne; } raise eTwo; } exit { v = 0; WAIT }
  on eOne goto T with { assert 1 != @; } on eTwo goto T with { assert 2 != @; } } state T { ignore eNext, eLast; } } event eOne; event eTwo;`,
		"where a function returns to":     `on eGo do { if (v == 1) { f(); assert 1 != @; } else { f(); assert 2 != @; } } } fun f() { v = 0; WAIT } }`,
		"which function it is in":         `on eGo do { if (v == 1) { f(); } else { g(); } } } fun f() { v = 0; WAIT assert 1 != @; } fun g() { v = 0; WAIT assert 2 != @; } }`,
		"which local a function gives":    `on eGo do { var x: int; var y: int; if (v == 1) { x = f(); } else { y = f(); } assert x + 2 * y != @; } } fun f(): int { v = 0; WAIT return 1; } }`,
		"which variable a function gives": `on eGo do { if (v == 1) { u = f(); } else { w = f(); } assert u + 2 * w != @; } } fun f(): int { v = 0; WAIT return 1; } }`,
		"a variable set before the call":  `on eGo do { v = 2; if ($) { v = 1; } f(); CHECK } } fun f() { WAIT } }`,
		"the next entry, over the exit":   `on eGo goto T; exit { v = 2; if ($) { v = 1; } WAIT } } state T { ignore eNext, eLast; entry { CHECK v = 0; } } }`,
		"a with, over the exit":           `on eGo goto T with { CHECK v = 0; } exit { v = 2; if ($) { v = 1; } WAIT } } state T { ignore eNext, eLast; } }`,
		"dividing for an argument unread": `on eGo do { f(10 / (v - @)); } } fun f(x: int) { } }`,
		"a local before its var":          `on eGo do { if (v != @) { var x: int; } v = 0; WAIT u = x; } } }`,
		"one function, exit and with": `on eGo do { if (v == @) { send this, eNext; } v = 0; WAIT send this, eOne; } exit f; on eOne goto T with f; }
  fun f() { receive { case eNext: { } } } state T { ignore eLast; on eNext do { assert false; } } } event eOne;`,
	} {
		t.Run(name, func(t *testing.T) {
			for _, k := range []string{"1", "2", "3"} { // it is never 3
				if k == "3" && strings.Contains(body, "- @") {
					continue
				}
				src := strings.ReplaceAll(strings.ReplaceAll(chosen("1", body), "CHECK", check), "@", k)
				prog, err := parse(t, src)
				if err != nil {
					t.Fatal(err)
				}
				for tc, err := range prog.Checks() {
					if err != nil {
						t.Fatal(err)
					}
					o := p.Options{Workers: 1, PureInts: p.IntRange{Lo: 0, Hi: 2}}
					if r := bothWays(t, prog, tc, o); k == "3" && !r.Proven() || k != "3" && r.Bug == nil {
						t.Errorf("%s: %d states, complete %v, bug %+v", k, r.States, r.Complete, r.Bug)
					}
				}
			}
		})
	}
}

// TestDeadCountOnce: states that differ in a variable no code reads before writing it are one.
func TestDeadCountOnce(t *testing.T) {
	const later = ` goto T; } } state T { on eLast do { assert v + u < 9; } } }`
	for name, body := range map[string]string{
		"never read":               `on eGo goto T; } state T { on eLast do { } } }`,
		"only counted":             `on eGo do { v = v + 1; goto T; } } state T { on eLast do { v = v * 2; } } }`,
		"for another never read":   `on eGo do { u = v; goto T; } } state T { on eLast do { u = u + v; } } }`,
		"set first":                `on eGo do { v = 0;` + later,
		"set in both branches":     `on eGo do { if ($) { v = 0; } else { v = 1; }` + later,
		"set by the next entry":    `on eGo goto T; } state T { entry { v = 0; } on eLast do { assert v == 0; } } }`,
		"set by a with function":   `on eGo goto T with { v = 0; } } state T { on eLast do { assert v == 0; } } }`,
		"set in a receive's cases": `on eGo do { receive { case eLast: { v = 0; } } assert v == 0; } } }`,
		"kept in parts":            `on eGo do { t.a = v; m[v] = v; s += (v); s -= (v); q += (sizeof(q), v); goto T; } } state T { on eLast do { } } }`,
		"only told to people":      `on eGo do { print format("{0}", v); assert u == 0, format("v is {0}", v); goto T; } } state T { on eLast do { } } }`,
		"a local, over a send":     `on eGo do { var x: int; x = v; v = x; WAIT } } }`,
		"an argument":              `on eGo do { f(v); } } fun f(x: int) { var y: int; y = x; WAIT } }`,
		"a local a call sets":      `on eGo do { var x: int; x = v; v = 0; x = f(); assert x == 0; } } fun f(): int { WAIT return 0; } }`,
		"a local, in a loop":       `on eGo do { var x: int; var i: int; while (i < 2) { x = v; WAIT x = 0; i = i + 1; } v = x; assert v == 0; } } }`,
	} {
		t.Run(name, func(t *testing.T) {
			states := func(ones string) int {
				prog, err := parse(t, chosen(ones, body))
				if err != nil {
					t.Fatal(err)
				}
				r := bothWays(t, prog, prog.DefaultTest(), p.Options{Workers: 1})
				if !r.Proven() {
					t.Fatalf("bug %+v, complete %v", r.Bug, r.Complete)
				}
				return r.States
			}
			if apart, one := states("1"), states("2"); apart != one {
				t.Errorf("%d states, %d where v is always 2", apart, one)
			}
		})
	}
}

var (
	randomDead     = flag.Int("random-dead", 500, "programs TestDeadRandom makes")
	randomDeadFrom = flag.Uint64("random-dead-from", 1, "the seed of the first")
)

// deadGen makes programs of one machine with many variables and locals, few of them read, and all the ways that code
// goes on and waits.
type deadGen struct {
	picker
	strings.Builder
	loops int
}

// deadAt is where a statement is: what it may do there.
type deadAt struct {
	depth        int
	goes         int  // the states it may go to, the last so many
	raises       bool // it may raise
	calls, waits bool
	loop         bool // in one
	value        bool // a return gives a value, and none is in a case
	inCase       bool
}

func (g *deadGen) global() string { return g.one("a", "b", "c", "d", "t.x", "t.y", "m[0]") }
func (g *deadGen) name() string   { return g.one(g.global(), g.global(), "p", "q", "u.x", "u.y") }
func (g *deadGen) printf(format string, args ...any) {
	fmt.Fprintf(g, format, args...)
}

func (g *deadGen) block(n int, at deadAt) {
	g.printf("{ ")
	for range n {
		g.stmt(at)
	}
	g.printf("} ")
}

func (g *deadGen) stmt(at deadAt) {
	inner := at
	inner.depth--
	switch k := g.IntN(32); {
	case k < 4:
		g.printf("%s = %d; ", g.name(), g.IntN(3))
	case k < 5:
		g.printf("t = (x = %s, y = %d); ", g.name(), g.IntN(3))
	case k < 6:
		g.printf("m = default(map[int, int]); m[0] = %s; ", g.name())
	case k < 10:
		from := g.one(g.name(), "2 - "+g.name(), "choose(3)", "peek()", "("+g.name()+" + 1) % 3")
		if at.calls && g.IntN(3) == 0 {
			from = g.one("h("+g.name()+")", "(h("+g.name()+") + "+g.name()+") % 3", "("+g.name()+" + h("+g.name()+")) % 3")
		}
		g.printf("%s = %s; ", g.name(), from)
	case k < 12:
		g.printf("assert !(%s == %d && %s == %d), format(\"{0}\", %s); ", g.name(), g.IntN(3), g.name(), g.IntN(3), g.name())
	case k < 18 && at.depth > 0:
		g.printf("if (%s) ", g.one("$", "$", g.name()+" == 1", g.name()+" == peek()"))
		g.block(1+g.IntN(2), inner)
		if g.IntN(2) == 0 {
			g.printf("else ")
			g.block(1, inner)
		}
	case k < 20 && at.depth > 0:
		g.loops++
		inner.loop = true
		g.printf("i%d = 0; while (i%d < 2) { i%d = i%d + 1; ", g.loops, g.loops, g.loops, g.loops)
		g.block(2, inner)
		g.printf("} ")
	case k < 21:
		g.printf("foreach (%s in two()) ", g.one("a", "b", "p", "q"))
		if inner.loop = true; at.depth == 0 {
			inner = deadAt{waits: at.waits, value: at.value, inCase: at.inCase}
		}
		g.block(1+g.IntN(2), inner)
	case k < 23 && at.loop:
		g.printf("if (%s) { %s; } ", g.one("$", g.name()+" == 0"), g.one("break", "continue"))
	case k < 24:
		switch {
		case !at.value:
			g.printf("if ($) { return; } ")
		case !at.inCase:
			g.printf("if ($) { return p; } ")
		}
	case k < 26 && at.goes > 0:
		g.printf("if ($) { goto S%d; } ", 3-g.IntN(at.goes))
	case k < 27 && at.raises:
		g.printf("if ($) { raise eR; } ")
	case k < 29 && at.calls:
		g.printf("%s(); ", g.one("f", "g"))
	case k < 30: // another machine and a spec keep what was true when it was evaluated
		if g.IntN(3) == 0 {
			g.printf("announce eV, %s; ", g.name())
			break
		}
		g.printf("if (used < 3) { used = used + 1; %s; } ", g.one("send kid, eV, "+g.name(), "kid = new Kid("+g.name()+")"))
	case at.waits:
		inner.waits, inner.inCase = false, true
		g.printf("receive { case e0: { %stoken(); ", g.one("", "", "var p: int; ", "var q: int; ")) // its own
		g.stmt(inner)
		g.stmt(inner)
		g.printf("} case e1: { token(); ")
		g.stmt(inner)
		g.printf("} } ")
	}
}

func deadProgram(seed uint64) string {
	g := &deadGen{picker: picker{rand.New(rand.NewPCG(seed, 2))}} //nolint:gosec // a test's programs
	body := func(head string, n int, at deadAt, tail string) string {
		g.Reset()
		g.loops = 0
		g.block(n, at)
		code := g.String()
		vars := "var p: int; var q: int; var u: (x: int, y: int); "
		for i := range g.loops {
			vars += fmt.Sprintf("var i%d: int; ", i+1)
		}
		return "{ " + vars + head + code + tail + "}\n"
	}
	var b strings.Builder
	fmt.Fprintf(&b, `event e0; event e1; event eR; event eV: int;
spec Last observes eV { var last: int; start state S { on eV do (n: int) { assert !(last == %d && n == %d); last = n; } } }
machine Kid { var got: int;
  start state S { entry (n: int) { got = n; } on eV do (n: int) { assert !(got == %d && n == %d); got = n; } } }
`, g.IntN(3), g.IntN(3), g.IntN(3), g.IntN(3))
	b.WriteString(`
fun two(): seq[int] { var s: seq[int]; if ($) { s += (0, 1); s += (1, 2); } return s; }
machine Main { var kid: machine; var used: int; var a: int; var b: int; var c: int; var d: int; var t: (x: int, y: int); var m: map[int, int];
  fun token() { if ($) { send this, e0; } else { send this, e1; } }
  fun peek(): int { return ` + g.global() + `; }
`)
	b.WriteString("  fun h(n: int): int " + body("p = n; ", 2, deadAt{depth: 1, waits: true, value: true}, "return "+g.name()+"; "))
	b.WriteString("  fun f() " + body("", 2, deadAt{depth: 1, goes: 1}, ""))
	b.WriteString("  fun g() " + body("", 2, deadAt{depth: 1, raises: true, waits: true}, ""))
	b.WriteString("  start state I { entry { m[0] = 0; kid = new Kid(0); token(); goto S0; } }\n")
	for s := range 4 {
		fmt.Fprintf(&b, "  state S%d {\n", s)
		if s < 3 { // the way goes up to S3, so that no entries go round
			b.WriteString("    entry " + body("", 1+g.IntN(2), deadAt{depth: 1, goes: 3 - s, raises: true, calls: true, waits: true}, ""))
		} else {
			b.WriteString("    entry " + body("", 1, deadAt{depth: 1}, ""))
		}
		if g.IntN(3) == 0 {
			b.WriteString("    exit " + body("", 1, deadAt{depth: 1}, ""))
		}
		b.WriteString("    on eR do " + body("", 1, deadAt{depth: 1, goes: 1}, ""))
		for e := range 2 {
			if g.IntN(4) == 0 {
				fmt.Fprintf(&b, "    on e%d goto S%d with %s", e, g.IntN(4), body("token(); ", 1, deadAt{depth: 1}, ""))
			} else {
				fmt.Fprintf(&b, "    on e%d do %s", e, body("token(); ", 2, deadAt{depth: 2, goes: 4, raises: true, calls: true, waits: true}, ""))
			}
		}
		b.WriteString("  }\n")
	}
	b.WriteString("}\ntest tc [main=Main]: assert Last in { Main, Kid };\n")
	return b.String()
}

// TestDeadRandom: on random programs, leaving dead variables out hides no bug and makes none.
func TestDeadRandom(t *testing.T) {
	t.Parallel()
	bugs, proven, left, wrong := 0, 0, 0, 0
	for i := range *randomDead {
		seed := *randomDeadFrom + uint64(i) //nolint:gosec // a count
		src := deadProgram(seed)
		prog, err := parse(t, src)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		tc := prog.Tests[0]
		o := p.Options{Exhaustive: true, SearchMemory: searchMemory, Workers: 1, MaxSteps: 200, Schedules: 20000}
		with := prog.Check(t.Context(), tc, o)
		o.NoReduce = true
		without := prog.Check(t.Context(), tc, o)
		switch {
		case with.Bug == nil && !with.Complete || without.Bug == nil && !without.Complete:
			left++
		case (with.Bug == nil) != (without.Bug == nil):
			if wrong++; wrong < 4 {
				t.Errorf("seed %d: %+v, without the reduction %+v\n%s", seed, with.Bug, without.Bug, src)
			}
		case with.Bug != nil:
			bugs++
		default:
			proven++ // the two may share a mistake
			if r := prog.Check(t.Context(), tc, p.Options{Schedules: 100, MaxSteps: 200, Workers: 1}); r.Bug != nil {
				t.Errorf("seed %d: proven, but a random schedule has %+v\n%s", seed, r.Bug, src)
			}
		}
	}
	t.Logf("%d proven, %d with a bug, %d not finished, %d wrong", proven, bugs, left, wrong)
}
