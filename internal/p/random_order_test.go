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

func (prog *ordProgram) source(rules [][ordMachines]int) string {
	var b strings.Builder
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
					fmt.Fprintf(&b, " case e%d: { seen = seen * 8 + %d;", ev, ev+1)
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
		fmt.Fprintf(&b, "pure to%d(): M%d;\naxiom to%d() != default(M%d);\nmachine M%d {\n  var seen: int;\n", m, m, m, m, m)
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
					fmt.Fprintf(&b, "    on e%d do { seen = seen * 8 + %d;", ev, ev+1)
					body(r.body)
				}
			}
			if st.null != nil {
				fmt.Fprintf(&b, "    on null do { seen = seen * 8 + %d;", ordNull+1)
				body(*st.null)
			}
			b.WriteString("  }\n")
		}
		fmt.Fprintf(&b, "}\ninit-condition forall (m: M%d) :: m.seen == 0;\n", m)
	}
	var names []string
	for i, r := range rules {
		fmt.Fprintf(&b, "invariant r%d: !(to0().seen == %d && to1().seen == %d && to2().seen == %d);\n", i, r[0], r[1], r[2])
		names = append(names, fmt.Sprintf("r%d", i))
	}
	fmt.Fprintf(&b, "Proof { prove %s; }\n", strings.Join(names, ", "))
	return b.String()
}

// ordConfig is a state of the reference. Its parts aren't changed in place.
type ordConfig struct {
	ms [ordMachines]ordMachine
}

type ordMachine struct {
	started, moved bool // moved: in the second state
	seen           int
	inbox          []int8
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
	for i, ev := range m.inbox {
		how := st.on[ev].how
		if m.waiting {
			if _, ok := m.todo.waits[ev]; !ok {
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

// reach is what the machines can have taken together between handlers, as rules name it, and the most steps of a run: with P's inboxes,
// or inOrder false, each handler at once and any message next. ok is false past limit states.
func (prog *ordProgram) reach(inOrder bool, limit int) (got map[[ordMachines]int]bool, steps int, ok bool) {
	got = map[[ordMachines]int]bool{}
	seen := map[string]bool{}
	todo := []ordConfig{{}}
	push := func(c ordConfig) {
		if k := fmt.Sprintf("%+v", c.key()); !seen[k] {
			seen[k] = true
			todo = append(todo, c)
		}
	}
	for len(todo) > 0 {
		if len(seen) > limit {
			return nil, 0, false
		}
		c := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		var took [ordMachines]int
		between, all := true, 0
		for id, m := range c.ms {
			took[id] = m.seen
			between = between && (m.todo == nil || m.waiting)
			all += m.steps
		}
		if between {
			got[took], steps = true, max(steps, all)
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
					ev := m.inbox[at]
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
		to := &c.ms[s.to]
		to.inbox = append(slices.Clip(to.inbox), s.ev)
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
		out = append(out, m.started, m.moved, m.seen, m.inbox, m.waiting, m.steps)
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
		ordersAgree(t, *randomOrders, false, 100, p.VerifyOptions{Explore: 1 << 20})
	})
	t.Run("solved", func(t *testing.T) {
		t.Parallel()
		ordersAgree(t, *randomOrders/3, true, ordSolved, p.VerifyOptions{})
	})
}

// ordersAgree runs the search of o on n programs in which the order matters, of up to most steps.
func ordersAgree(t *testing.T, n int, small bool, most int, o p.VerifyOptions) {
	t.Helper()
	told := 0
	for seed := *randomOrdersFrom; n > 0; seed++ {
		prog := newOrdProgram(seed, small)
		right, steps, ok := prog.reach(true, 20000)
		if !ok || steps > most {
			continue
		}
		all, _, ok := prog.reach(false, 20000)
		if !ok {
			continue
		}
		var can, cannot [][ordMachines]int
		for r := range all {
			if right[r] {
				can = append(can, r)
			} else {
				cannot = append(cannot, r)
			}
		}
		for r := range right {
			if !all[r] {
				t.Fatalf("seed %d: %v is reached in order, but not in any", seed, r)
			}
		}
		if len(cannot) == 0 {
			continue
		}
		n--
		pick := rand.New(rand.NewPCG(seed, 12)) //nolint:gosec // a test's
		var rules [][ordMachines]int
		for _, rs := range [][][ordMachines]int{can, cannot} {
			slices.SortFunc(rs, func(a, b [ordMachines]int) int { return slices.Compare(a[:], b[:]) })
			pick.Shuffle(len(rs), func(i, j int) { rs[i], rs[j] = rs[j], rs[i] })
			rules = append(rules, rs[:min(len(rs), 4)]...)
		}
		told += len(rules)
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
				if traced && !right[r] || !traced && right[r] && len(res.Search.Unknown) == 0 {
					t.Errorf("r%d is reached %v, a trace %v; %+v\n%s", i, right[r], traced, res.Search, src)
				}
			}
			if len(res.Search.Unknown) > 0 {
				t.Logf("the solver gave up: %v", res.Search.Unknown)
			}
		})
	}
	t.Logf("%d rules", told)
}
