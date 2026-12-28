package p_test

import (
	"flag"
	"fmt"
	"math/bits"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomChecks     = flag.Int("random-checks", 1000, "programs TestRandomChecks makes")
	randomChecksFrom = flag.Uint64("random-checks-from", 1, "the seed of the first")
)

// A reference for check -x: programs as trees, written out as P and explored here a statement at a time, with nothing of
// pogo's own search, interpreter or reductions.

type refOp int

const (
	refInc      refOp = iota // n goes round 0, 1, 2
	refSetPeer               // peer = val
	refSend                  // send to, ev, val
	refAnnounce              // announce ev, val
	refIf                    // if (cond) a else b
	refGoto                  // goto states[k]
	refHalt                  // raise halt
	refAssert                // assert cond
	refReceive               // a takes eA, b takes eB
	refNew                   // m = new W, its peer val
)

type refStmt struct {
	id, k   int
	op      refOp
	ev      refEvent
	to, val refName
	cond    refCond
	a, b    []*refStmt
}

type refEvent int8

const (
	evA refEvent = iota
	evB
	evGo
	evMark
	evDone
)

var refEvents = []string{"eA", "eB", "eGo", "eMark", "eDone"}

// refName is a variable holding a machine: the event's, a receive case's, or the machine's own.
type refName int

const (
	refArg refName = iota
	refTaken
	refPeer
	refBoss
	refThis
)

var refNames = []string{"m", "r", "peer", "boss", "this"}

type refCond struct {
	kind refCondKind
	x, y refName
	k    int8
}

type refCondKind int

const (
	refFlip  refCondKind = iota // $
	refFair                     // $$
	refN                        // n == k
	refSame                     // x == y
	refOther                    // x != y
	refPure                     // c() == k
)

func (w *refWriter) cond(c refCond) string {
	x, y := w.name(c.x), w.name(c.y)
	switch c.kind {
	case refFlip:
		return "$"
	case refFair:
		return "$$"
	case refN:
		if w.odd() {
			return fmt.Sprintf("isN(%d)", c.k)
		}
		return fmt.Sprintf("%s == %d", w.n, c.k)
	case refSame:
		if c.y == refPeer && w.odd() {
			return "isPeer(" + x + ")"
		}
		return x + " == " + y
	case refOther:
		return x + " != " + y
	case refPure:
		return fmt.Sprintf("c() == %d", c.k)
	}
	return ""
}

// refReact is what a state does with an event.
type refReact struct {
	how  int // 0: do body; 1: ignore; 2: defer
	body []*refStmt
}

type refState struct {
	entry []*refStmt
	on    [2]refReact
}

const (
	refStart = iota // creates and sends; Main's only
	refS
	refT
	refU // refU and refV go round without an event
	refV
)

var refStates = []string{"I", "S", "T", "U", "V"}

type refProgram struct {
	kinds [2][]refState // Main's states and W's
	pure  bool
}

type refGen struct {
	picker
	stmts int
	pure  bool // conditions may ask c(), a pure function without a body
	asked bool // one does
	pairs bool // only the ring announces: each eMark, and its eDone past a choice and a goto
}

func (g *refGen) stmt(s refStmt) *refStmt {
	g.stmts++
	s.id = g.stmts
	return &s
}

func (g *refGen) name(scope []refName) refName { return scope[g.IntN(len(scope))] }

func (g *refGen) condition(scope []refName) refCond {
	c := refCond{x: g.name(scope), y: g.name(scope), k: int8(g.IntN(3))} //nolint:gosec // 0 to 2
	switch k := g.IntN(10); {
	case k < 2:
		c.kind = refFlip
	case k < 5:
		c.kind = refFair
	case k < 7:
		c.kind = refN
	case k < 9 && g.pure:
		c.kind, g.asked = refPure, true
	case k < 9:
		c.kind = refSame
	default:
		c.kind = refOther
	}
	return c
}

// body is some statements of a handler: where sends, each way through them sends at most once, so that queues stay short.
func (g *refGen) body(depth int, sends, waits bool, scope []refName) []*refStmt {
	var out []*refStmt
	add := func(s refStmt) { out = append(out, g.stmt(s)) }
	ab := func() refEvent { return refEvent(g.IntN(2)) } //nolint:gosec // eA or eB
	for range 1 + g.IntN(2) {
		switch k := g.IntN(20); {
		case k < 3:
			add(refStmt{op: refInc})
		case k < 6:
			add(refStmt{op: refSetPeer, val: g.name(scope)})
		case k < 10 && !g.pairs:
			add(refStmt{op: refAnnounce, ev: evMark + refEvent(g.IntN(2)), val: g.name(scope)}) //nolint:gosec // eMark or eDone
		case k < 12 && waits:
			waits = false
			add(refStmt{op: refSend, to: refThis, ev: ab(), val: g.name(scope)})
			taken := append(slices.Clone(scope), refTaken)
			add(refStmt{op: refReceive, a: g.body(0, false, false, taken), b: g.body(0, false, false, taken)})
		case k < 16 && depth > 0:
			add(refStmt{op: refIf, cond: g.condition(scope), a: g.body(depth-1, sends, waits, scope), b: g.body(depth-1, sends, waits, scope)})
			sends = false
		case k < 18 && depth > 0 && !sends:
			leave := refStmt{op: refGoto, k: refS + g.IntN(4)}
			if g.pairs {
				leave.k = refU
			}
			if g.IntN(6) == 0 {
				leave.op = refHalt
			}
			add(refStmt{op: refIf, cond: g.condition(scope), a: []*refStmt{g.stmt(leave)}})
		case k < 19 && g.IntN(8) == 0:
			add(refStmt{op: refAssert, cond: refCond{kind: []refCondKind{refOther, refN}[g.IntN(2)], x: refPeer, y: g.name(scope), k: int8(g.IntN(3))}}) //nolint:gosec // 0 to 2
		}
	}
	if sends && g.IntN(8) > 0 {
		add(refStmt{op: refSend, to: g.name(scope), ev: ab(), val: g.name(scope)})
	}
	return out
}

func (g *refGen) states() []refState {
	own := []refName{refPeer, refPeer, refBoss, refThis}
	out := make([]refState, len(refStates))
	for _, s := range []int{refS, refT} {
		for ev := range out[s].on {
			if k := g.IntN(14); k < 2 {
				out[s].on[ev].how = 1 + k
			} else {
				out[s].on[ev].body = g.body(2, true, true, append([]refName{refArg, refArg}, own...))
			}
		}
		if g.IntN(3) == 0 {
			out[s].entry = g.body(0, false, false, own)
		}
	}
	// the ring: a choice, or what the machine knows, may lead out of it
	round := func(to int, outs ...int) []*refStmt {
		return []*refStmt{
			g.stmt(refStmt{op: refIf, cond: g.condition(own), a: []*refStmt{g.stmt(refStmt{op: refGoto, k: to})}}),
			g.stmt(refStmt{op: refGoto, k: outs[g.IntN(len(outs))]}),
		}
	}
	out[refU].entry = round(refV, refS, refT, refV)
	out[refV].entry = round(refU, refS, refT, refU)
	tell := func(s int, ev refEvent, val refName) {
		out[s].entry = append([]*refStmt{g.stmt(refStmt{op: refAnnounce, ev: ev, val: val})}, out[s].entry...)
	}
	if g.pairs {
		out[refU].entry = round(refV, refV)
		tell(refU, evMark, refThis)
		tell(refV, evDone, refThis)
	} else {
		if g.IntN(3) == 0 {
			tell(refU, evMark+refEvent(g.IntN(2)), refPeer) //nolint:gosec // eMark or eDone
		}
		if g.IntN(3) == 0 {
			tell(refV, evMark, refPeer)
		}
	}
	return out
}

func newRefProgram(seed uint64) *refProgram {
	g := &refGen{picker: picker{rand.New(rand.NewPCG(seed, 1))}} //nolint:gosec // a test's programs
	g.pure, g.pairs = g.IntN(4) == 0, g.IntN(5) == 0
	out := &refProgram{}
	for k := range out.kinds {
		out.kinds[k] = g.states()
	}
	out.pure = g.asked
	var start []*refStmt
	for range 1 + g.IntN(2) {
		start = append(start, g.stmt(refStmt{op: refNew, val: refPeer}))
		if g.IntN(2) == 0 {
			start = append(start, g.stmt(refStmt{op: refSetPeer, val: refArg}))
		}
		if g.IntN(3) > 0 {
			start = append(start, g.stmt(refStmt{op: refSend, to: refArg, ev: evA, val: g.name([]refName{refThis, refPeer, refArg})}))
		}
	}
	if !g.pairs && g.IntN(2) == 0 {
		start = append(start, g.stmt(refStmt{op: refAnnounce, ev: evMark, val: g.name([]refName{refThis, refPeer, refArg})}))
	}
	start = append(start, g.stmt(refStmt{op: refSend, to: refThis, ev: evGo}))
	out.kinds[0][refStart].entry = start
	return out
}

// refWriter writes a program as P: plainly, or where dressed in ways that say the same through functions, loops, exits and
// parts of variables.
type refWriter struct {
	strings.Builder
	n, peer string // the variables
	dressed bool
	count   int // of the places where it had a choice
}

func (w *refWriter) odd() bool {
	w.count++
	return w.dressed && w.count*w.count%7 > 2
}

func (w *refWriter) name(x refName) string {
	if x == refPeer {
		return w.peer
	}
	return refNames[x]
}

func (w *refWriter) printf(format string, args ...any) { fmt.Fprintf(w, format, args...) }

func (w *refWriter) block(ss []*refStmt) {
	end := "} "
	if w.odd() {
		w.printf("{ while (true) ")
		end = "break; } } "
	}
	w.printf("{ ")
	for _, s := range ss {
		w.stmt(s)
	}
	w.printf("%s", end)
}

func (w *refWriter) stmt(s *refStmt) {
	switch s.op {
	case refInc:
		if w.odd() {
			w.printf("inc(); ")
			return
		}
		w.printf("if (%s == 2) { %s = 0; } else { %s = %s + 1; } ", w.n, w.n, w.n, w.n)
	case refSetPeer:
		if w.odd() {
			w.printf("setPeer(%s); ", w.name(s.val))
			return
		}
		w.printf("%s = %s; ", w.peer, w.name(s.val))
	case refSend:
		if s.ev == evGo {
			w.printf("send this, eGo; ")
			return
		}
		w.printf("send %s, %s, %s; ", w.name(s.to), refEvents[s.ev], w.name(s.val))
	case refAnnounce:
		w.printf("announce %s, %s; ", refEvents[s.ev], w.name(s.val))
	case refIf:
		w.printf("if (%s) ", w.cond(s.cond))
		w.block(s.a)
		w.printf("else ")
		w.block(s.b)
	case refGoto:
		if w.odd() {
			w.printf("go%s(); ", refStates[s.k])
			return
		}
		w.printf("goto %s; ", refStates[s.k])
	case refHalt:
		w.printf("raise halt; ")
	case refAssert:
		w.printf("assert %s; ", w.cond(s.cond))
	case refReceive:
		w.printf("receive { case eA: (r: machine) ")
		w.block(s.a)
		w.printf("case eB: (r: machine) ")
		w.block(s.b)
		w.printf("} ")
	case refNew:
		w.printf("m = new W((boss = this, peer = %s)); ", w.name(s.val))
	}
}

const refSpecs = `event eA: machine; event eB: machine; event eGo; event eMark: machine; event eDone: machine;
spec Live observes eMark, eDone { var who: machine;
  start cold state C { on eMark do (m: machine) { who = m; goto H; } ignore eDone; }
  hot state H { on eDone do (m: machine) { if (m == who) { goto C; } } ignore eMark; } }
spec Any observes eMark, eDone {
  start cold state C { on eMark goto W; ignore eDone; }
  state W { on eMark goto H; on eDone goto C; }
  hot state H { on eDone goto C; on eMark goto W; } }
` + onceSpec

// write is the program as P, dressed or not.
func (rp *refProgram) write(dressed bool) string {
	w := &refWriter{n: "n", peer: "peer", dressed: dressed}
	vars := "var n: int; var peer: machine;"
	if w.odd() || dressed && len(rp.kinds[0][refS].entry) > 0 {
		w.n, w.peer, vars = "own.n", "at[0]", "var own: (n: int, was: machine); var at: map[int, machine];"
	}
	w.printf("%s", refSpecs)
	if rp.pure {
		w.printf("pure c(): int;\n")
	}
	for k, states := range rp.kinds {
		w.printf("machine %s { %s var boss: machine;\n", []string{"Main", "W"}[k], vars)
		if dressed {
			w.printf("  fun inc() { %s = %s + 1; if (%s == 3) { %s = 0; } }\n  fun setPeer(m: machine) { %s = m; }\n",
				w.n, w.n, w.n, w.n, w.peer)
			w.printf("  fun isN(k: int): bool { return %s == k; }\n  fun isPeer(m: machine): bool { if (m == %s) { return true; } return false; }\n", w.n, w.peer)
			for i := refS; i < len(states); i++ {
				w.printf("  fun go%s() { goto %s; }\n", refStates[i], refStates[i])
			}
		}
		if k == 0 {
			w.printf("  start state I { defer eA, eB; on eGo goto S; entry { var m: machine; boss = this; %s = this; ", w.peer)
			for _, s := range states[refStart].entry {
				w.stmt(s)
			}
		} else {
			w.printf("  start state I { entry (s: (boss: machine, peer: machine)) { boss = s.boss; %s = s.peer; goto S; ", w.peer)
		}
		w.printf("} }\n")
		for i := refS; i < len(states); i++ {
			w.printf("  state %s { ", refStates[i])
			if w.odd() {
				w.printf("exit { var was: machine; was = %s; %s = boss; %s = was; } ", w.peer, w.peer, w.peer)
			}
			w.printf("entry ")
			w.block(states[i].entry)
			w.printf("\n")
			for ev, r := range states[i].on {
				switch r.how {
				case 0:
					w.printf("    on %s do (m: machine) ", refEvents[ev])
					w.block(r.body)
					w.printf("\n")
				case 1:
					w.printf("    ignore %s;\n", refEvents[ev])
				case 2:
					w.printf("    defer %s;\n", refEvents[ev])
				}
			}
			w.printf("  }\n")
		}
		w.printf("}\n")
	}
	for _, s := range []string{"Live", "Any", "Once"} {
		w.printf("test tc%s [main=Main]: assert %s in { Main, W };\n", s, s)
	}
	return w.String()
}

// ---- the reference search ----

type refPark int8

const (
	refUnstarted refPark = iota
	refIdle
	refPaused // after a send or a new
	refWaits  // in a receive
	refDead
)

// refCont is what a machine has left of its handler.
type refCont struct {
	stmts []*refStmt // not empty
	next  *refCont
}

func (c *refCont) push(ss []*refStmt) *refCont {
	if len(ss) == 0 {
		return c
	}
	return &refCont{ss, c}
}

type refMsg struct {
	ev  refEvent
	val int8
}

type refMachine struct {
	kind, state, n int8
	park           refPark
	vars           [4]int8 // by refName
	queue          []refMsg
	cont           *refCont
}

// refConfig is a state: between two steps where run is -1, else inside a step of machine run.
type refConfig struct {
	ms    []refMachine
	run   int8
	setUp bool // Main's start is still running, and pure functions' values wait for its end
	c     int8 // c()'s value
	spec  struct{ state, who, n int8 }
}

func (c *refConfig) clone() *refConfig {
	d := *c
	d.ms = slices.Clone(c.ms)
	return &d
}

//nolint:gosec // all small, or -1
func (c *refConfig) key() string {
	b := []byte{byte(c.run), byte(c.c), byte(c.spec.state), byte(c.spec.who), byte(c.spec.n)}
	if c.setUp {
		b[1] |= 64
	}
	for _, m := range c.ms {
		b = append(b, byte(m.kind), byte(m.state), byte(m.n), byte(m.park), byte(m.vars[0]), byte(m.vars[1]), byte(m.vars[2]), byte(m.vars[3]), byte(len(m.queue)))
		for _, e := range m.queue {
			b = append(b, byte(e.ev), byte(e.val))
		}
		for k := m.cont; k != nil; k = k.next {
			b = append(b, byte(k.stmts[0].id>>8), byte(k.stmts[0].id))
		}
		b = append(b, 255, 255)
	}
	return string(b)
}

type refEdge struct {
	to    int32
	mover int8
	place int32 // the $$ it goes through, 0 for none
	way   int8  // which way, as a bit
}

type refSearch struct {
	prog  *refProgram
	spec  string
	nodes []*refConfig
	known map[string]int32
	out   [][]refEdge
	on    []uint32 // the machines enabled, between steps
}

// next is the queued event machine m takes, -1 for none.
func (r *refSearch) next(m *refMachine) int {
	return slices.IndexFunc(m.queue, func(e refMsg) bool {
		switch {
		case m.park == refWaits:
			return e.ev == evA || e.ev == evB
		case m.state == refStart:
			return e.ev == evGo
		default:
			return r.prog.kinds[m.kind][m.state].on[e.ev].how != 2
		}
	})
}

func (r *refSearch) enabled(c *refConfig, i int) bool {
	m := &c.ms[i]
	switch {
	case c.setUp && i != 0, m.park == refDead:
		return false
	case m.park == refUnstarted, m.park == refPaused:
		return true
	}
	return r.next(m) >= 0
}

func (c *refConfig) value(x refName) int8 {
	if x == refThis {
		return c.run + 1
	}
	return c.ms[c.run].vars[x]
}

// holds is a condition without a choice.
func (c *refConfig) holds(k refCond) bool {
	switch k.kind {
	case refN:
		return c.ms[c.run].n == k.k
	case refSame:
		return c.value(k.x) == c.value(k.y)
	case refOther:
		return c.value(k.x) != c.value(k.y)
	case refPure:
		return c.c == k.k
	case refFlip, refFair:
	}
	panic("a choice")
}

// The specs' states; Once stays in the first.
const (
	refCold = iota
	refHot
	refWarm
)

// announce tells the spec of ev; false: its assertion fails.
func (r *refSearch) announce(c *refConfig, ev refEvent, val int8) bool {
	s := &c.spec
	switch r.spec {
	case "tcLive":
		if s.state == refCold && ev == evMark {
			s.state, s.who = refHot, val
		} else if s.state == refHot && ev == evDone && s.who == val {
			s.state = refCold
		}
	case "tcAny":
		switch {
		case ev == evDone:
			s.state = refCold
		case s.state == refWarm:
			s.state = refHot
		default:
			s.state = refWarm
		}
	case "tcOnce":
		if ev == evDone {
			return s.n == 0 || val == s.who
		}
		if val == s.who {
			s.n = 1
		}
		s.who = val
	}
	return true
}

// enter makes m run state s's entry, whatever it had left.
func (r *refSearch) enter(m *refMachine, s int) {
	m.state, m.cont = int8(s), (*refCont)(nil).push(r.prog.kinds[m.kind][s].entry) //nolint:gosec // a state
}

// steps are the ways on from c; a bug ends the search.
func (r *refSearch) steps(c *refConfig, to func(*refConfig, refEdge)) (bug string) {
	if c.run < 0 {
		moves, waits := false, false
		for i := range c.ms {
			waits = waits || c.ms[i].park == refWaits
			if !r.enabled(c, i) {
				continue
			}
			moves = true
			d := c.clone()
			d.run = int8(i) //nolint:gosec // a few machines
			m := &d.ms[i]
			switch m.park {
			case refUnstarted:
				r.enter(m, []int{refStart, refS}[m.kind])
			case refPaused:
			default:
				at := r.next(m)
				e := m.queue[at]
				m.queue = slices.Concat(m.queue[:at], m.queue[at+1:])
				switch {
				case m.park == refWaits:
					s := m.cont.stmts[0]
					rest := m.cont.next.push(m.cont.stmts[1:])
					m.vars[refTaken] = e.val
					m.cont = rest.push([][]*refStmt{s.a, s.b}[e.ev])
				case e.ev == evGo:
					if m.state != refStart {
						return "eGo unhandled"
					}
					r.enter(m, refS)
				default:
					if on := r.prog.kinds[m.kind][m.state].on[e.ev]; on.how == 0 {
						m.vars[refArg], m.cont = e.val, m.cont.push(on.body)
					}
				}
			}
			m.park = refIdle
			to(d, refEdge{mover: d.run})
		}
		switch {
		case moves:
		case waits:
			return "deadlock"
		case c.spec.state == refHot:
			return "ends hot"
		}
		return ""
	}
	d := c.clone()
	m := &d.ms[d.run]
	e := refEdge{mover: d.run}
	if m.cont == nil { // the handler ended
		m.vars[refArg], m.vars[refTaken] = 0, 0
		d.run, d.setUp = -1, d.setUp && c.run != 0
		to(d, e)
		return ""
	}
	s := m.cont.stmts[0]
	if s.op == refReceive { // its case runs from here once it takes an event
		m.park, d.run = refWaits, -1
		to(d, e)
		return ""
	}
	m.cont = m.cont.next.push(m.cont.stmts[1:])
	pause := func() { m.park, d.run = refPaused, -1 }
	switch s.op {
	case refInc:
		m.n = (m.n + 1) % 3
	case refSetPeer:
		m.vars[refPeer] = d.value(s.val)
	case refSend:
		if t := &d.ms[d.value(s.to)-1]; t.park != refDead {
			t.queue = append(slices.Clone(t.queue), refMsg{s.ev, d.value(s.val)})
		}
		pause()
	case refAnnounce:
		if !r.announce(d, s.ev, d.value(s.val)) {
			return "the spec's assertion"
		}
	case refIf:
		if s.cond.kind == refFlip || s.cond.kind == refFair {
			for way, ss := range [][]*refStmt{s.a, s.b} {
				b := d.clone()
				b.ms[b.run].cont = m.cont.push(ss)
				e := e
				if s.cond.kind == refFair {
					e.place, e.way = int32(s.id), 1<<way //nolint:gosec // small
				}
				to(b, e)
			}
			return ""
		}
		if d.holds(s.cond) {
			m.cont = m.cont.push(s.a)
		} else {
			m.cont = m.cont.push(s.b)
		}
	case refGoto:
		r.enter(m, s.k)
		m.vars[refArg], m.vars[refTaken] = 0, 0
	case refHalt:
		*m = refMachine{kind: m.kind, park: refDead}
		d.run = -1
	case refAssert:
		if !d.holds(s.cond) {
			return "an assertion"
		}
	case refNew:
		d.ms = append(d.ms, refMachine{kind: 1, vars: [4]int8{refPeer: d.value(s.val), refBoss: d.value(refThis)}})
		m = &d.ms[d.run]
		m.vars[refArg] = int8(len(d.ms)) //nolint:gosec // a few machines
		pause()
	case refReceive:
	}
	to(d, e)
	return ""
}

// seen says P looks for hot states in c: between steps and at a choice.
func (c *refConfig) seen() bool {
	if c.run < 0 {
		return true
	}
	k := c.ms[c.run].cont
	return k != nil && k.stmts[0].op == refIf && k.stmts[0].cond.kind <= refFair
}

// find explores the test named spec: its bug, "" for none, and whether at most limit states let it finish.
func (rp *refProgram) find(spec string, limit int) (bug string, done bool) {
	r := &refSearch{prog: rp, spec: spec, known: map[string]int32{}}
	node := func(c *refConfig) int32 {
		k := c.key()
		n, ok := r.known[k]
		if !ok {
			n = int32(len(r.nodes)) //nolint:gosec // at most limit
			r.known[k] = n
			r.nodes = append(r.nodes, c)
		}
		return n
	}
	values := int8(1)
	if rp.pure {
		values = 3
	}
	for v := range values {
		node(&refConfig{run: -1, c: v, setUp: rp.pure, ms: []refMachine{{vars: [4]int8{refPeer: 1, refBoss: 1}}}})
	}
	for i := 0; i < len(r.nodes); i++ {
		if len(r.nodes) > limit {
			return "", false
		}
		c := r.nodes[i]
		var out []refEdge
		if bug := r.steps(c, func(d *refConfig, e refEdge) {
			e.to = node(d)
			out = append(out, e)
		}); bug != "" {
			return bug, true
		}
		on := uint32(0)
		for k := range c.ms {
			if c.run < 0 && r.enabled(c, k) {
				on |= 1 << k
			}
		}
		r.out, r.on = append(r.out, out), append(r.on, on)
	}
	if r.stuck() {
		return "a step that never ends", true
	}
	all := make([]int32, len(r.nodes))
	for i := range all {
		all[i] = int32(i) //nolint:gosec // at most limit
	}
	if spec != "tcOnce" && r.fairHot(all, map[[2]int32]bool{}) {
		return "a fair hot cycle", true
	}
	return "", true
}

// stuck says some step can reach a point it never ends from.
func (r *refSearch) stuck() bool {
	back := make([][]int32, len(r.nodes))
	ends := make([]bool, len(r.nodes))
	var todo []int32
	for n, es := range r.out {
		for _, e := range es {
			back[e.to] = append(back[e.to], int32(n)) //nolint:gosec // at most limit
		}
		if r.nodes[n].run < 0 {
			ends[n] = true
			todo = append(todo, int32(n)) //nolint:gosec // at most limit
		}
	}
	for len(todo) > 0 {
		n := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		for _, b := range back[n] {
			if !ends[b] {
				ends[b] = true
				todo = append(todo, b)
			}
		}
	}
	return slices.Contains(ends, false)
}

// fairHot says a fair run can stay in ns for good with the spec hot now and then and never cold: it moves every machine
// that is always enabled there, and takes every $$ it comes to both ways. unfair are the $$ (mover, place) no longer
// gone through.
func (r *refSearch) fairHot(ns []int32, unfair map[[2]int32]bool) bool {
	in := make(map[int32]int, len(ns)) // to its component, from 1
	for _, n := range ns {
		if r.nodes[n].spec.state != refCold {
			in[n] = 0
		}
	}
	inside := func(n int32, e refEdge) bool {
		c, ok := in[e.to]
		return ok && c == in[n] && !unfair[[2]int32{int32(e.mover), e.place}]
	}
	for _, part := range components(ns, in, func(n int32, to func(int32)) {
		for _, e := range r.out[n] {
			if inside(n, e) {
				to(e.to)
			}
		}
	}) {
		always, moved, hot, between := ^uint32(0), uint32(0), false, false
		ways := map[[2]int32]int8{}
		for _, n := range part {
			hot = hot || r.nodes[n].spec.state == refHot && r.nodes[n].seen()
			if r.nodes[n].run < 0 {
				between = true
				always &= r.on[n]
			}
			for _, e := range r.out[n] {
				if inside(n, e) {
					moved |= 1 << e.mover
					if e.place > 0 {
						ways[[2]int32{int32(e.mover), e.place}] |= e.way
					}
				}
			}
		}
		if !hot || !between || moved == 0 || always&^moved != 0 {
			continue
		}
		less := map[[2]int32]bool{}
		for at, w := range ways {
			if bits.OnesCount8(uint8(w)) == 1 { //nolint:gosec // two bits
				less[at] = true
			}
		}
		if len(less) == 0 {
			return true
		}
		for at := range unfair {
			less[at] = true
		}
		if r.fairHot(part, less) {
			return true
		}
	}
	return false
}

// components are the strongly connected parts of ns under next, numbered in in (Kosaraju's algorithm).
func components(ns []int32, in map[int32]int, next func(n int32, to func(int32))) [][]int32 {
	seen, back := map[int32]bool{}, map[int32][]int32{}
	var order []int32
	for _, root := range ns {
		if _, ok := in[root]; !ok || seen[root] {
			continue
		}
		type visit struct {
			n    int32
			next []int32
		}
		var calls []visit
		enter := func(n int32) {
			seen[n] = true
			v := visit{n: n}
			next(n, func(to int32) {
				v.next = append(v.next, to)
				back[to] = append(back[to], n)
			})
			calls = append(calls, v)
		}
		enter(root)
		for len(calls) > 0 {
			c := &calls[len(calls)-1]
			if len(c.next) == 0 {
				order = append(order, c.n)
				calls = calls[:len(calls)-1]
				continue
			}
			n := c.next[0]
			c.next = c.next[1:]
			if !seen[n] {
				enter(n)
			}
		}
	}
	var parts [][]int32
	for _, root := range slices.Backward(order) {
		if in[root] > 0 {
			continue
		}
		part := []int32{root}
		in[root] = len(parts) + 1
		for i := 0; i < len(part); i++ {
			for _, b := range back[part[i]] {
				if in[b] == 0 {
					in[b] = len(parts) + 1
					part = append(part, b)
				}
			}
		}
		parts = append(parts, part)
	}
	return parts
}

// TestRandomChecks: on random programs, check -x calls proven what the reference search finds no bug in, and finds a bug
// only where it does.
func TestRandomChecks(t *testing.T) {
	t.Parallel()
	var proven, wrong, left int
	bugs := map[string]int{}
	for i := range *randomChecks {
		seed := *randomChecksFrom + uint64(i) //nolint:gosec // a count
		rp := newRefProgram(seed)
		src := rp.write(i%2 == 1)
		prog, err := parse(t, src)
		if err != nil {
			t.Fatalf("seed %d: %v\n%s", seed, err, src)
		}
		for _, tc := range prog.Tests {
			want, done := rp.find(tc.Name, 60000)
			if !done {
				left++
				continue
			}
			got := prog.Check(t.Context(), tc, p.Options{Exhaustive: true, Workers: 1 + i/2%2*3, NoReduce: i%5 == 4, Timeout: 5 * time.Second,
				PureInts: p.IntRange{Lo: 0, Hi: 2}, Worlds: i % 4})
			switch {
			case got.Proven() && want != "":
				wrong++
				t.Errorf("seed %d, %s: proven, but the reference finds %s\n%s", seed, tc.Name, want, src)
			case got.Bug != nil && want == "":
				wrong++
				t.Errorf("seed %d, %s: the reference finds no bug, check does: %s\n%s", seed, tc.Name, got.Bug.Msg, src)
			case got.Proven():
				proven++
			case got.Bug != nil:
				bugs[want]++
			default:
				left++
			}
		}
		if wrong > 3 {
			break
		}
	}
	t.Logf("%d proven, bugs by kind: %v, %d too big or not finished, %d wrong", proven, bugs, left, wrong)
}
