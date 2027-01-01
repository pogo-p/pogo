package p_test

import (
	"flag"
	"fmt"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomOrders     = flag.Int("random-orders", 12, "programs TestRandomOrders makes")
	randomOrdersFrom = flag.Uint64("random-orders-from", 1, "the seed of the first")
)

// Programs of three machines that send each other events and keep what they took, in order. What they can have taken together is
// worked out here too, with P's inboxes and a switch after any send, by nothing of pogo's.

const (
	ordMachines = 3
	ordEvents   = 4 // one that a handler takes is before those it sends, so every run ends
	ordNull     = ordEvents
	ordSolved   = 5 // the most steps of a program for the solver's search: more take it minutes
)

type ordSend struct{ to, ev int8 }

// ordBody is what a handler does: it sends, then waits for one of an event or more, and sends again.
type ordBody struct {
	sends []ordSend
	waits map[int8][]ordSend
	moves bool // then it goes to the second state
}

type ordReact struct {
	how  p.TransKind
	body ordBody
}

type ordState struct {
	on   [ordEvents]ordReact
	null *ordBody
}

type ordProgram [ordMachines]struct {
	entry  ordBody
	states [2]ordState
}

// newOrdProgram is the program of seed: a small one has one machine send at the start, and few others.
func newOrdProgram(seed uint64, small bool) *ordProgram {
	g := picker{rand.New(rand.NewPCG(seed, 11))} //nolint:gosec // a test's
	sends := func(past, most int) (out []ordSend) {
		for range g.IntN(most + 1) {
			if past+1 < ordEvents {
				out = append(out, ordSend{int8(g.IntN(ordMachines)), int8(past + 1 + g.IntN(ordEvents-past-1))}) //nolint:gosec // small
			}
		}
		return out
	}
	body := func(past, most int) ordBody {
		b := ordBody{sends: sends(past, most), moves: g.IntN(3) == 0}
		if g.IntN(6) == 0 {
			b.waits = map[int8][]ordSend{}
			for range 1 + g.IntN(2) {
				ev := g.IntN(ordEvents)
				b.waits[int8(ev)] = sends(max(ev, past), 1) //nolint:gosec // small
			}
		}
		return b
	}
	prog := &ordProgram{}
	for m := range prog {
		if prog[m].entry = body(-1, 3); small && m > 0 {
			prog[m].entry = ordBody{}
		}
		prog[m].entry.moves = false
		for s := range prog[m].states {
			st := &prog[m].states[s]
			for ev := range st.on {
				r := ordReact{how: p.Do, body: body(ev, 2)}
				if small && g.IntN(4) > 0 {
					r.body.sends = nil
				}
				if k := g.IntN(8); k == 0 {
					r = ordReact{how: p.Ignore}
				} else if k < 3 && s == 0 {
					r = ordReact{how: p.Defer}
				}
				r.body.moves = r.body.moves && s == 0
				st.on[ev] = r
			}
			if s == 0 && g.IntN(4) == 0 {
				st.null = &ordBody{sends: sends(0, 2), moves: true}
			}
		}
	}
	return prog
}

// ordRule is a rule in pogo's syntax, and whether a run breaks it.
type ordRule struct {
	text   string
	broken bool
}

// source is prog in P, with rules, and for each of hot a spec that is hot while the machines have taken just that.
func (prog *ordProgram) source(rules []ordRule, hot ...[ordMachines]int) string {
	var b strings.Builder
	id := 0 // the machine being written
	takes := func(what string, ev int) {
		if fmt.Fprintf(&b, "%s { seen = seen * 8 + %d;", what, ev+1); hot != nil {
			fmt.Fprintf(&b, " announce eTook, (m = %d, n = %d);", id, ev+1)
		}
	}
	for ev := range ordEvents {
		fmt.Fprintf(&b, "event e%d;\n", ev)
	}
	out := func(ss []ordSend) {
		for _, s := range ss {
			fmt.Fprintf(&b, " send to%d(), e%d;", s.to, s.ev)
		}
	}
	body := func(c ordBody) {
		out(c.sends)
		if c.waits != nil {
			b.WriteString(" receive {")
			for ev := range int8(ordEvents) {
				if ss, ok := c.waits[ev]; ok {
					takes(fmt.Sprintf(" case e%d:", ev), int(ev))
					out(ss)
					b.WriteString(" }")
				}
			}
			b.WriteString(" }")
		}
		if c.moves {
			b.WriteString(" goto T;")
		}
		b.WriteString(" }\n")
	}
	for m, d := range prog {
		id = m
		fmt.Fprintf(&b, "pure to%d(): M%d;\naxiom to%d() != default(M%d);\naxiom forall (m: M%d) :: m == to%d();\nmachine M%d {\n  var seen: int;\n",
			m, m, m, m, m, m, m)
		for s, st := range d.states {
			if s == 0 {
				b.WriteString("  start state S {\n    entry {")
				body(d.entry)
			} else {
				b.WriteString("  state T {\n")
			}
			for ev, r := range st.on {
				switch r.how {
				case p.Ignore:
					fmt.Fprintf(&b, "    ignore e%d;\n", ev)
				case p.Defer:
					fmt.Fprintf(&b, "    defer e%d;\n", ev)
				default:
					takes(fmt.Sprintf("    on e%d do", ev), ev)
					body(r.body)
				}
			}
			if st.null != nil {
				takes("    on null do", ordNull)
				body(*st.null)
			}
			b.WriteString("  }\n")
		}
		fmt.Fprintf(&b, "}\ninit-condition forall (m: M%d) :: m.seen == 0;\n", m)
	}
	if hot != nil {
		b.WriteString("event eTook: (m: int, n: int);\n")
	}
	for i, took := range hot {
		at, off := "  hot state At", "  start state Off"
		if took == [ordMachines]int{} {
			at, off = "  start hot state At", "  state Off"
		}
		const on = " { on eTook do (p: (m: int, n: int)) { add(p); "
		fmt.Fprintf(&b, "spec H%d observes eTook {\n%s%sif (!here()) { goto Off; } } }\n%s%sif (here()) { goto At; } } }\n", i, at, on, off, on)
		var add, here []string
		for m, seen := range took {
			fmt.Fprintf(&b, "  var a%d: int;\n", m)
			add = append(add, fmt.Sprintf("if (p.m == %d) { a%d = a%d * 8 + p.n; }", m, m, m))
			here = append(here, fmt.Sprintf("a%d == %d", m, seen))
		}
		fmt.Fprintf(&b, "  fun add(p: (m: int, n: int)) { %s }\n  fun here(): bool { return %s; }\n}\n", strings.Join(add, " "), strings.Join(here, " && "))
		for m := range took {
			fmt.Fprintf(&b, "init-condition H%d.a%d == 0;\n", i, m)
		}
	}
	var proofs strings.Builder
	for i, r := range rules {
		fmt.Fprintf(&b, "invariant r%d: %s;\n", i, r.text)
		fmt.Fprintf(&proofs, " prove r%d;", i) // each on its own
	}
	return b.String() + "Proof {" + proofs.String() + " }\n"
}

// ordConfig is a state of the reference. Its parts aren't changed in place.
type ordConfig struct {
	ms     [ordMachines]ordMachine
	traced bool // its messages tell which were sent before which
	over   bool // and there are more than they can tell
}

// ordMessage is an event in an inbox; traced, past are the messages sent before it, each a bit, its own being id.
type ordMessage struct {
	ev       int8
	id, past uint64
}

const ordSends = 64 / ordMachines // the most messages of a machine that can be told apart

type ordMachine struct {
	started, moved bool // moved: in the second state
	seen           int
	inbox          []ordMessage
	posted         int      // traced, how many messages it sent
	knows          uint64   // and those sent before its next one
	todo           *ordBody // what is left of its handler; nil between two
	waiting        bool
	steps          int // the steps of verify it took, an ignored event's too
}

// in is the state that machine id, which is m, is in.
func (prog *ordProgram) in(id int, m *ordMachine) *ordState {
	if m.moved {
		return &prog[id].states[1]
	}
	return &prog[id].states[0]
}

// next calls to with each place in the inbox of machine id, which is m, that it may take now, and -1 for the null event.
func (prog *ordProgram) next(id int, m *ordMachine, inOrder bool, to func(at int)) {
	st := prog.in(id, m)
	for i, msg := range m.inbox {
		how := st.on[msg.ev].how
		if m.waiting {
			if _, ok := m.todo.waits[msg.ev]; !ok {
				continue
			}
			how = p.Do
		}
		if how != p.Defer {
			if to(i); inOrder {
				return
			}
		}
	}
	if !m.waiting && st.null != nil {
		to(-1)
	}
}

// reach is what the machines can have taken together between handlers, as rules name it, each with whether a run ends with it, and the
// most steps of a run: with P's inboxes, or inOrder false, each handler at once and any message next. It calls visit, if given, with
// each state between handlers. ok is false past 20000 states.
func (prog *ordProgram) reach(inOrder bool, visit func(*ordConfig)) (got map[[ordMachines]int]bool, steps int, ok bool) {
	got = map[[ordMachines]int]bool{}
	seen := map[string]bool{}
	todo := []ordConfig{{traced: visit != nil}}
	goesOn := false // the state being looked at
	push := func(c ordConfig) {
		goesOn = true
		if k := fmt.Sprintf("%+v", c.key()); !seen[k] {
			seen[k] = true
			todo = append(todo, c)
		}
	}
	for len(todo) > 0 {
		if len(seen) > 20000 {
			return nil, 0, false
		}
		c := todo[len(todo)-1]
		if c.over {
			return nil, 0, false
		}
		todo, goesOn = todo[:len(todo)-1], false
		var took [ordMachines]int
		between, all := true, 0
		for id, m := range c.ms {
			took[id] = m.seen
			between = between && (m.todo == nil || m.waiting)
			all += m.steps
		}
		if between {
			if !got[took] {
				got[took] = false // reached
			}
			if steps = max(steps, all); visit != nil {
				visit(&c)
			}
		}
		for id := range c.ms {
			m := c.ms[id]
			run := func(b ordBody) { // m goes on with b
				n := c
				m := m
				m.todo, m.waiting = &b, false
				n.ms[id] = m
				if inOrder {
					push(n)
					return
				}
				for n.send(id) { //nolint:revive // at once
				}
				push(n)
			}
			switch {
			case !m.started:
				m.started, m.steps = true, 1
				run(prog[id].entry)
			case m.todo != nil && !m.waiting:
				n := c
				n.send(id)
				push(n)
			default:
				from := m
				prog.next(id, &from, inOrder, func(at int) {
					m = from
					m.steps++
					st := prog.in(id, &m)
					if at < 0 {
						m.seen = m.seen*8 + ordNull + 1
						run(*st.null)
						return
					}
					ev := m.inbox[at].ev
					m.knows |= m.inbox[at].past | m.inbox[at].id
					m.inbox = slices.Delete(slices.Clone(m.inbox), at, at+1)
					if m.waiting {
						m.seen = m.seen*8 + int(ev) + 1
						run(ordBody{sends: m.todo.waits[ev], moves: m.todo.moves})
						return
					}
					if st.on[ev].how == p.Ignore {
						n := c
						n.ms[id] = m
						push(n)
						return
					}
					m.seen = m.seen*8 + int(ev) + 1
					run(st.on[ev].body)
				})
			}
		}
		if !goesOn {
			got[took] = true
		}
	}
	return got, steps, true
}

// send has machine id do the next part of its handler: a send, its wait, or its end. It says whether another follows at once.
func (c *ordConfig) send(id int) bool {
	m := &c.ms[id]
	b := *m.todo
	switch {
	case len(b.sends) > 0:
		s := b.sends[0]
		b.sends = b.sends[1:]
		m.todo = &b
		msg := ordMessage{ev: s.ev}
		if c.traced {
			msg.id, msg.past = 1<<(id*ordSends+m.posted), m.knows
			m.knows |= msg.id
			m.posted++
			c.over = m.posted == ordSends
		}
		to := &c.ms[s.to]
		to.inbox = append(slices.Clip(to.inbox), msg)
		return true
	case b.waits != nil:
		m.waiting = true
	default:
		m.moved, m.todo = m.moved || b.moves, nil
	}
	return false
}

func (c *ordConfig) key() (out []any) {
	for _, m := range c.ms {
		out = append(out, m.started, m.moved, m.seen, m.inbox, m.waiting, m.steps, m.knows)
		if m.todo != nil {
			out = append(out, *m.todo)
		}
	}
	return out
}

// TestOrderSymmetry: with the order kept, states that are each other with machines renamed count as one, and no others do.
func TestOrderSymmetry(t *testing.T) {
	t.Parallel()
	const most = 81 // past each n: two senders, a digit of base 3 for each message
	var src strings.Builder
	src.WriteString(`event eOne; event eTwo; pure b(): B; axiom b() != default(B);
machine A { start state S { entry { send b(), eOne; send b(), eTwo; } } }
machine B { var n: int; start state S { on eOne do { n = n * 3 + 1; } on eTwo do { n = n * 3 + 2; } } }
init-condition forall (x: B) :: x == b() && x.n == 0;
Theorem T {
`)
	var want []string
	for n := range most {
		fmt.Fprintf(&src, "  invariant not%d: forall (x: B) :: x.n != %d;\n", n, n)
		ones, ok := 0, true // from the last message to the first, one eOne at most is ahead of its eTwo
		var digits []int
		for v := n; v > 0; v /= 3 {
			digits = append(digits, v%3)
		}
		twos := 0
		for _, d := range slices.Backward(digits) {
			switch d {
			case 0:
				ok = false
			case 1:
				ones++
			case 2:
				twos++
			}
			ok = ok && ones <= 2 && twos <= ones
		}
		if ok {
			want = append(want, fmt.Sprintf("invariant T_not%d", n))
		}
	}
	src.WriteString("}\nProof { prove T; }\n")
	explored := map[p.SymmetryMode]int{}
	for _, mode := range []p.SymmetryMode{p.SymmetryOff, p.SymmetryOn} {
		res, err := program(t, src.String()).Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: time.Second, Machines: 3,
			Messages: 1, SearchTimeout: searchTime, Depth: 1, Explore: 1 << 20, Symmetry: mode})
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for _, c := range res.Counterexamples {
			got = append(got, c.What)
		}
		slices.Sort(got)
		if slices.Sort(want); !slices.Equal(got, want) {
			t.Errorf("symmetry %v: broken %v, want %v", mode, got, want)
		}
		explored[mode] = res.Search.Explored
	}
	if explored[p.SymmetryOn] >= explored[p.SymmetryOff] {
		t.Errorf("states %v, want fewer up to renaming", explored)
	}
	t.Logf("states %v", explored)
}

// TestRandomOrders: each of verify's searches has a trace to what the machines can take together with P's inboxes, and none to what
// they only could with messages in any order.
func TestRandomOrders(t *testing.T) {
	t.Run("explored", func(t *testing.T) {
		t.Parallel()
		ordersAgree(t, *randomOrders, false, 100, p.VerifyOptions{Explore: 1 << 20}, tookRules)
	})
	t.Run("solved", func(t *testing.T) {
		t.Parallel()
		ordersAgree(t, *randomOrders/3, true, ordSolved, p.VerifyOptions{}, tookRules)
	})
}

// TestRandomBefore: the solver's search has a trace to just the rules with before that a run with P's inboxes breaks, and a proof has
// none of those.
func TestRandomBefore(t *testing.T) {
	ordersAgree(t, *randomOrders, true, ordSolved, p.VerifyOptions{}, beforeRules)
}

// TestRandomHotEnds: verify has a trace that ends in a spec's hot state just where a run with P's inboxes ends in it, be it that others
// pass through it.
func TestRandomHotEnds(t *testing.T) {
	t.Parallel()
	hot, ends, early := 0, 0, 0
	t.Cleanup(func() {
		t.Logf("%d hot states: runs end in %d of them, and only without P's order in %d", hot, ends, early)
	})
	for seed, left := *randomOrdersFrom, *randomOrders; left > 0; seed++ {
		prog := newOrdProgram(seed, false)
		got, _, ok := prog.reach(true, nil)
		if !ok || len(got) < 4 {
			continue
		}
		left--
		unordered, _, _ := prog.reach(false, nil)
		took := slices.SortedFunc(maps.Keys(got), func(a, b [ordMachines]int) int { return slices.Compare(a[:], b[:]) })
		pick := rand.New(rand.NewPCG(seed, 13)) //nolint:gosec // a test's
		pick.Shuffle(len(took), func(i, j int) { took[i], took[j] = took[j], took[i] })
		slices.SortStableFunc(took, func(a, b [ordMachines]int) int { // first those that runs only pass through, by another order end in
			of := func(k [ordMachines]int) int {
				if !got[k] && unordered[k] {
					return 0
				}
				return 1
			}
			return of(a) - of(b)
		})
		took = took[:min(len(took), 6)]
		for end := range got {
			if got[end] && !slices.Contains(took, end) && len(took) < 8 {
				took = append(took, end)
			}
		}
		hot += len(took)
		for _, k := range took {
			if got[k] {
				ends++
			} else if unordered[k] {
				early++
			}
		}
		src := prog.source([]ordRule{{"true", false}}, took...)
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			res, err := program(t, src).Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Machines: ordMachines, Messages: 1,
				Timeout: time.Second, SearchTimeout: 10 * time.Second, Depth: 1, Explore: 1 << 20, Unroll: 4})
			if err != nil {
				t.Fatalf("%v\n%s", err, src)
			}
			for i, k := range took {
				if found := slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.Hot == "At" && c.What == fmt.Sprintf("spec H%d", i) }); found != got[k] {
					t.Errorf("a run ends in H%d's hot state: %v, a trace: %v; %+v\n%s", i, got[k], found, res.Search, src)
				}
			}
			if len(res.Search.Unexplored) > 0 {
				t.Errorf("not explored: %v", res.Search.Unexplored)
			}
		})
	}
}

// some picks up to most of rules that a run breaks, and of those that none does.
func some(seed uint64, rules []ordRule, most int) (out []ordRule) {
	pick := rand.New(rand.NewPCG(seed, 12)) //nolint:gosec // a test's
	slices.SortFunc(rules, func(a, b ordRule) int { return strings.Compare(a.text, b.text) })
	pick.Shuffle(len(rules), func(i, j int) { rules[i], rules[j] = rules[j], rules[i] })
	for _, broken := range []bool{true, false} {
		n := 0
		for _, r := range rules {
			if r.broken == broken && n < most {
				out = append(out, r)
				n++
			}
		}
	}
	return out
}

// tookRules are rules on what prog's machines took, and the most steps of a run; none where P's order makes no difference.
func tookRules(t *testing.T, prog *ordProgram, seed uint64) ([]ordRule, int) {
	t.Helper()
	right, steps, ok := prog.reach(true, nil)
	if !ok {
		return nil, 0
	}
	all, _, ok := prog.reach(false, nil)
	if !ok || len(all) == len(right) {
		return nil, 0
	}
	for r := range right {
		if _, is := all[r]; !is {
			t.Fatalf("seed %d: %v is reached in order, but not in any", seed, r)
		}
	}
	var rules []ordRule
	for r := range all {
		_, broken := right[r]
		rules = append(rules, ordRule{fmt.Sprintf("!(to0().seen == %d && to1().seen == %d && to2().seen == %d)", r[0], r[1], r[2]), broken})
	}
	return some(seed, rules, 4), steps
}

// beforeRules are rules on which of prog's messages were sent before which, and the most steps of a run: each says something of some run.
func beforeRules(t *testing.T, prog *ordProgram, seed uint64) ([]ordRule, int) {
	t.Helper()
	type rule struct {
		ordRule
		x, y, k, l, form int // on events ex to machine k and ey to machine l
		told             bool
	}
	var rules []*rule
	const events = ordEvents * ordEvents
	for n := range 6 * events * ordMachines * ordMachines { // every one
		r := &rule{form: n % 6, x: n / 6 % ordEvents, y: n / 6 / ordEvents % ordEvents, k: n / 6 / events % ordMachines, l: n / 6 / events / ordMachines}
		if r.y > 0 && (r.form == 2 || r.form == 3) { // it has no y
			continue
		}
		x, y := fmt.Sprintf("x: e%d", r.x), fmt.Sprintf("y: e%d", r.y)
		onX, onY := fmt.Sprintf("inflight x && x targets to%d()", r.k), fmt.Sprintf("inflight y && y targets to%d()", r.l)
		switch r.form {
		case 0, 1:
			r.text = fmt.Sprintf("forall (%s, %s) :: %s && %s ==> %s(x before y)", x, y, onX, onY, []string{"", "!"}[r.form])
		case 2, 3:
			r.text = fmt.Sprintf("forall (%s) :: %s ==> %s(x before to%d())", x, onX, []string{"", "!"}[r.form-2], r.l)
		case 4:
			r.text = fmt.Sprintf("forall (%s) :: %s ==> (exists (%s) :: x targets to%d() && x before y)", y, onY, x, r.k)
		case 5: // of any other event, no goto
			var of []string
			for ev := range ordEvents {
				if ev != r.x {
					of = append(of, fmt.Sprintf("x is e%d", ev))
				}
			}
			r.text = fmt.Sprintf("forall (x: event, %s) :: %s && %s && (%s) ==> x before y", y, onX, onY, strings.Join(of, " || "))
		}
		rules = append(rules, r)
	}
	_, steps, ok := prog.reach(true, func(c *ordConfig) {
		for _, r := range rules {
			if r.broken {
				continue
			}
			to := c.ms[r.l].inbox
			if r.form == 2 || r.form == 3 {
				to = []ordMessage{{past: c.ms[r.l].knows}}
			}
			for _, y := range to {
				if r.form != 2 && r.form != 3 && int(y.ev) != r.y {
					continue
				}
				found := false
				for _, x := range c.ms[r.k].inbox {
					if (int(x.ev) == r.x) == (r.form == 5) {
						continue
					}
					before := y.past&x.id != 0
					found = found || before
					if r.form != 4 {
						r.told = true
						r.broken = r.broken || before == (r.form == 1 || r.form == 3)
					}
				}
				if r.form == 4 {
					r.told = true
					r.broken = r.broken || !found
				}
			}
		}
	})
	if !ok {
		return nil, 0
	}
	var known, others []ordRule
	for _, r := range rules {
		switch {
		case !r.told:
		case r.form == 2: // the one that often has a proof with no other rule
			known = append(known, r.ordRule)
		default:
			others = append(others, r.ordRule)
		}
	}
	took, _ := tookRules(t, prog, seed) // what before has a proof assume of the steps leaves each of P's runs
	return slices.Concat(some(seed, known, 2), some(seed, others, 3), took), steps
}

// ordersAgree runs the search of o on n programs that rulesOf has rules for, of up to most steps, and where the rules need a solver their proofs.
func ordersAgree(t *testing.T, n int, small bool, most int, o p.VerifyOptions, rulesOf func(*testing.T, *ordProgram, uint64) ([]ordRule, int)) {
	t.Helper()
	told, broken := 0, 0
	var proved atomic.Int32
	t.Cleanup(func() { t.Logf("%d rules, %d of them broken by a run, %d proved", told, broken, proved.Load()) })
	for seed := *randomOrdersFrom; n > 0; seed++ {
		prog := newOrdProgram(seed, small)
		rules, steps := rulesOf(t, prog, seed)
		if len(rules) == 0 || steps > most {
			continue
		}
		n--
		told += len(rules)
		for _, r := range rules {
			if r.broken {
				broken++
			}
		}
		src, o := prog.source(rules), o
		o.Strategy, o.Workers, o.Machines, o.Messages, o.Timeout, o.SearchTimeout, o.Unroll = p.StrategySearch, 2, ordMachines, 1, time.Second, 10*time.Second, 4
		if o.Depth = 1; o.Explore == 0 {
			o.Depth = steps
		}
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			res, err := program(t, src).Verify(t.Context(), o)
			if err != nil {
				t.Fatalf("%v\n%s", err, src)
			}
			for i, r := range rules {
				traced := slices.ContainsFunc(res.Counterexamples, func(c p.Counterexample) bool { return c.What == fmt.Sprintf("invariant r%d", i) })
				if traced && !r.broken || !traced && r.broken && len(res.Search.Unknown) == 0 {
					t.Errorf("r%d is broken %v, a trace %v; %+v\n%s", i, r.broken, traced, res.Search, src)
				}
			}
			for _, c := range res.Counterexamples {
				if !c.Broken {
					t.Errorf("the replay disagrees: %s: %s%s\n%s", c.What, c.Unbroken, c.Unplayed, src)
				}
			}
			if len(res.Search.Unknown) > 0 {
				t.Logf("the solver gave up: %v", res.Search.Unknown)
			}
			if o.Explore > 0 {
				return
			}
			o.Strategy, o.Timeout = p.StrategyProof, 500*time.Millisecond
			if res, err = program(t, src).Verify(t.Context(), o); err != nil {
				t.Fatalf("%v\n%s", err, src)
			}
			for i, r := range rules {
				if len(res.Results[i].Failures()) > 0 {
					continue
				}
				if proved.Add(1); r.broken {
					t.Errorf("r%d is proved, though a run breaks it\n%s", i, src)
				}
			}
		})
	}
}
