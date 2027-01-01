package p

import (
	"runtime"
	"slices"
)

// The engine runs compiled code. A machine is data: its frames, innermost last, and the move it is in the middle of, so
// it stops in a handler by returning, and goes on from its frames.

// eachOf is a foreach under way: the elements it began with, and the next one.
type eachOf struct {
	elems []Value
	next  int
	set   bool // they are a set's or map's
}

// rest is the elements still to come.
func (it *eachOf) rest() Value {
	if it.set {
		s := &SetV{}
		s.keys = it.elems[it.next:]
		return s
	}
	return &SeqV{Elems: it.elems[it.next:]}
}

// phase is what the outermost frame of a machine runs.
type phase uint8

const (
	handling phase = iota // a handler or an entry, which a goto or raise may end
	exiting               // the exit function of the state it leaves
	passing               // the transition's function
)

// crossing is a machine's way to another state.
type crossing struct {
	phase   phase
	to      *StateDecl
	payload Value
	with    *FunDecl
}

// outgoing is a send, announce or new between its instructions.
type outgoing struct {
	to int
	ev event // a new's: only the payload
}

// spares are what a worker's finished calls and schedules leave for the next ones: most of what a schedule allocates.
type spares struct {
	frames   []*frame
	machines []*machine
	steps    int // since the worker last gave way
}

// maxSpares bounds each kind after a deep recursion or a run with thousands of machines.
const maxSpares = 1 << 10

// getFrame is a new frame with size locals.
func (s *spares) getFrame(size int) *frame {
	n := len(s.frames)
	if n == 0 {
		return &frame{locals: make([]Value, size)}
	}
	fr := s.frames[n-1]
	s.frames = s.frames[:n-1]
	if cap(fr.locals) < size {
		fr.locals = make([]Value, size)
	}
	fr.locals = fr.locals[:size]
	return fr
}

func (s *spares) putFrame(fr *frame) {
	if len(s.frames) == maxSpares {
		return
	}
	clear(fr.locals)
	clear(fr.iters)
	fr.iters = fr.iters[:0]
	s.frames = append(s.frames, fr)
}

// clone is fr for a machine to go on with, the values in both.
func (s *spares) clone(fr *frame) *frame {
	c := s.getFrame(len(fr.locals))
	c.code, c.pc, c.to, c.iters = fr.code, fr.pc, fr.to, append(c.iters, fr.iters...)
	for i, v := range fr.locals {
		c.locals[i] = Copy(v)
	}
	return c
}

// cloneAll appends clones of frs to out.
func (s *spares) cloneAll(out, frs []*frame) []*frame {
	for _, fr := range frs {
		out = append(out, s.clone(fr))
	}
	return out
}

// getMachine is a machine with nothing of an earlier one but its room and its name.
func (s *spares) getMachine() *machine {
	n := len(s.machines)
	if n == 0 {
		return &machine{}
	}
	m := s.machines[n-1]
	s.machines = s.machines[:n-1]
	return m
}

func (s *spares) putMachine(m *machine) {
	if len(s.machines) == maxSpares {
		return
	}
	for _, fr := range m.frames {
		s.putFrame(fr)
	}
	if cap(m.inbox) > maxSpares {
		m.inbox = nil
	}
	clear(m.vars)
	clear(m.inbox)
	clear(m.frames)
	*m = machine{self: m.self, scratch: m.scratch[:0], situation: situation{vars: m.vars[:0], inbox: m.inbox[:0], frames: m.frames[:0]}}
	s.machines = append(s.machines, m)
}

// breath is how many steps a worker takes without giving way: the garbage grows while the collector waits for its turn.
const breath = 1 << 9

func (s *spares) breathe() {
	if s.steps++; s.steps == breath {
		s.steps = 0
		runtime.Gosched()
	}
}

// leaves is what r, over, leaves for the next run; no one may look at its machines after.
func (r *run) leaves() spares {
	s := r.spares
	for _, ms := range [][]*machine{r.machines, r.monitors} {
		for _, m := range slices.Backward(ms) { // the last one is taken first: the next run's come in the same order
			s.putMachine(m)
		}
	}
	return s
}

// advance takes m's step: from its start, the next event or where it stopped, until it stops again or ends.
func (m *machine) advance() {
	defer func() {
		if rec := recover(); rec != nil {
			m.r.bug, m.r.failed = failure(m, rec), m
			m.park = dead
		}
	}()
	m.stopped, m.due, m.branched = false, false, false
	switch m.park {
	case unstarted:
		m.leaveFor(m.decl.Start, m.payload, nil)
	case idle:
		m.reacts(m.dequeue(), Pos{})
	case preempted, turning, receiving, dead: // its frames go on
	}
	if m.goOn(); m.stopped || m.park == dead {
		return
	}
	if m == m.r.holder {
		m.r.fixWorld(m)
	}
	m.park = idle
}

// observes runs monitor m's reaction to ev, all of it: a monitor never stops in a handler.
func (m *machine) observes(ev event) {
	if m.park != dead {
		m.reacts(ev, Pos{})
		m.goOn()
	}
}

// reacts begins the current state's reaction to ev, raised at raisedAt if raised.
func (m *machine) reacts(ev event, raisedAt Pos) {
	switch t := m.reaction(ev, raisedAt); {
	case t == nil:
		m.halted()
	case t.Kind == Do:
		m.start(t.Fun, ev.payload)
	case t.Kind == Goto:
		m.leaveFor(t.Target, ev.payload, t.Fun)
	}
}

// start begins handler f, if there is one, with an event's payload.
func (m *machine) start(f *FunDecl, payload Value) {
	if f == nil {
		return
	}
	fr := m.enters(f)
	if len(f.Params) == 1 {
		fr.locals[f.Params[0].Slot] = payload
	}
	m.frames = append(m.frames, fr)
}

// enters is a new frame of f.
func (m *machine) enters(f *FunDecl) *frame {
	c := f.code[m.r.mode]
	fr := m.r.getFrame(c.locals)
	fr.code, fr.pc, fr.to = c, 0, -1
	return fr
}

// leaveFor begins the move to state to: the current state's exit, function with, then to's entry.
func (m *machine) leaveFor(to *StateDecl, payload Value, with *FunDecl) {
	if m.move = (crossing{phase: exiting, to: to, payload: payload, with: with}); m.r.closed != nil { // it ends there
		return
	}
	if m.state != nil && m.state.Exit != nil {
		m.start(m.state.Exit, nil)
		return
	}
	m.onward()
}

// onward goes on with the move, one part of it over.
func (m *machine) onward() {
	mv := &m.move
	if mv.phase == exiting && mv.with != nil {
		mv.phase = passing
		payload := mv.payload
		if mv.to.Entry != nil {
			payload = Copy(payload) // the function and the entry each own theirs
		}
		m.start(mv.with, payload)
		return
	}
	from, to, payload := m.state, mv.to, mv.payload
	m.move = crossing{}
	m.arrive(to)
	if m.r.replay != nil && !m.decl.Spec {
		m.r.replay.goesTo(m, to, payload)
		return
	}
	m.start(to.Entry, payload)
	m.merge(from, to)
}

// abandon drops the step m was in the middle of when it failed.
func (m *machine) abandon() {
	for _, fr := range m.frames {
		m.r.putFrame(fr)
	}
	clear(m.scratch)
	m.frames, m.move, m.scratch = m.frames[:0], crossing{}, m.scratch[:0]
}

// waitsFor says the receive that fr stopped in takes event ev.
func (fr *frame) waitsFor(ev string) bool {
	return fr.code.ins[fr.pc].cases.waiting[ev] != nil
}

// takes is waitsFor with halt, which a machine takes in any receive.
func (fr *frame) takes(ev string) bool { return ev == haltEvent || fr.waitsFor(ev) }

// receives hands m, waiting in a receive that takes it, event ev, for goOn to go on with: a replay's messages aren't in inboxes.
func (m *machine) receives(ev event) {
	m.inbox, m.at = append(m.inbox[:0], ev), 1
	m.park, m.stopped = unstarted, false
}

// drop ends the handler for a goto or raise in it.
func (m *machine) drop() {
	switch m.move.phase {
	case exiting:
		m.fail(m.state.Pos, "goto or raise in an exit function")
	case passing:
		m.fail(m.move.with.Pos, "goto or raise in a transition function")
	case handling:
	}
	m.abandon()
}

// stop stops m in a handler: other machines may run now.
func (m *machine) stop(at park, pos Pos) {
	if m.decl.Spec { // reachable through a global function
		m.fail(pos, "spec %s can't send, create machines or receive", m)
	}
	m.park, m.stopped = at, true
}

// pause stops m in fr, to go on at pc, after a send or a new. The code up to the next one, an announce or the step's end only
// touches m, so the reduced search stops there instead: false.
func (m *machine) pause(fr *frame, pc int, pos Pos) bool {
	if d := m.r.dfs; d != nil && d.reduce && !m.decl.Spec {
		m.due = true
		return false
	}
	fr.pc = pc
	m.stop(preempted, pos)
	return true
}

// pauseDue is the pause left from the last send or new, if there is one.
func (m *machine) pauseDue(fr *frame, pc int, pos Pos) bool {
	if m.due {
		fr.pc = pc
		m.stop(preempted, pos)
	}
	return m.due
}

// count counts the statements that begin at an instruction.
func (m *machine) count(ticks []Pos) {
	before := m.r.ops
	if m.r.ops += len(ticks); m.r.ops > stepBudget {
		m.r.ops = stepBudget
		m.tick(ticks[max(0, stepBudget-before)])
	}
}

// goOn runs m's frames until it stops in one or none is left.
func (m *machine) goOn() {
	for len(m.frames) > 0 && !m.stopped {
		m.runs(m.frames[len(m.frames)-1])
	}
}

// runs runs frame fr until m stops in it or another frame is the innermost.
func (m *machine) runs(fr *frame) {
	ins := fr.code.ins
	for pc := fr.pc; ; {
		in := &ins[pc]
		pc++
		if len(in.ticks) > 0 {
			m.count(in.ticks)
		}
		switch in.op {
		case opDo:
			in.do(m, fr)
		case opTick:
		case opHead:
			if m.r.closed != nil {
				fr.pc, m.stopped = pc, true
				return
			}
		case opJump:
			pc = in.to
		case opIf:
			if in.cond(m, fr) {
				pc = in.to
			}
		case opUnless:
			if !in.cond(m, fr) {
				pc = in.to
			}
		case opCall:
			callee := m.enters(in.f)
			for i, x := range in.args { // arguments go straight into their slots
				callee.locals[in.f.Params[i].Slot] = x(m, fr)
			}
			callee.to, fr.pc = in.to, pc
			m.frames = append(m.frames, callee)
			return
		case opReturn:
			m.returns(fr, in.value(m, fr))
			return
		case opEach:
			coll := Copy(in.x(m, fr)) // shared, so a body changing the collection clones it
			elems, ok := elemsOf(coll)
			if !ok {
				m.fail(in.pos, "foreach needs a seq, set or map")
			}
			_, seq := coll.(*SeqV)
			fr.iters = append(fr.iters, eachOf{elems: elems, set: !seq})
			pc = in.to
		case opNext:
			it := &fr.iters[len(fr.iters)-1]
			if it.next == len(it.elems) {
				fr.leaveLoop()
				break
			}
			v := it.elems[it.next]
			it.next++
			in.set(m, fr, Copy(v))
			pc = in.to
		case opDone:
			fr.leaveLoop()
		case opSend:
			m.out.to = m.target(in.at(m, fr), in.pos)
			m.out.ev = m.given(fr, in)
			if m.pauseDue(fr, pc, in.pos) {
				return
			}
			pc++
			fallthrough
		case opSent:
			to := m.r.machines[m.out.to-1]
			if m.r.tracing {
				m.r.log("%s sends %s to %s%s", m, evString(m.out.ev), to, atLine(in.pos))
			}
			m.r.told.to = to.id
			m.r.notify(m.out.ev)
			if m.r.sendsFirst {
				m.stop(preempted, in.pos)
				fr.pc = pc
				return
			}
			pc++
			fallthrough
		case opQueue:
			to := m.r.machines[m.out.to-1]
			if to.park != dead {
				to.inbox = append(to.inbox, m.out.ev)
				to.changes()
			}
			m.out = outgoing{}
			if !m.r.sendsFirst && m.pause(fr, pc, in.pos) {
				return
			}
		case opAnnounce:
			m.out.ev = m.given(fr, in)
			if m.pauseDue(fr, pc, in.pos) {
				return
			}
		case opAnnounced:
			if m.r.tracing {
				m.r.log("%s announces %s%s", m, evString(m.out.ev), atLine(in.pos))
			}
			m.r.notify(m.out.ev)
			m.out = outgoing{}
		case opNew:
			m.out.ev.payload = in.value(m, fr)
			if m.pauseDue(fr, pc, in.pos) {
				return
			}
		case opMade:
			n := m.r.create(m.bound(in.create), m.out.ev.payload)
			m.out = outgoing{}
			if m.r.tracing {
				m.r.log("%s creates %s%s", m, n, atLine(in.create.Pos))
			}
			if in.to >= 0 {
				fr.locals[in.to] = n.self
			}
			if m.pause(fr, pc, in.create.Pos) {
				return
			}
		case opGoto:
			payload := in.value(m, fr)
			m.drop()
			m.leaveFor(in.state, payload, nil)
			return
		case opRaise:
			ev := m.given(fr, in)
			m.drop()
			m.reacts(ev, in.pos)
			return
		case opReceive:
			m.stop(receiving, in.pos)
			if m.r.tracing {
				m.r.log("%s waits to receive", m)
			}
			fr.pc = pc
			return
		case opReceived:
			ev := m.take(m.at - 1)
			m.at = 0
			f := in.cases.waiting[ev.name]
			if f == nil { // halt is taken even mid-receive
				m.move = crossing{}
				m.drop()
				m.halted()
				return
			}
			m.r.mark(f.part)
			if m.r.tracing {
				m.r.log("%s receives %s", m, evString(ev))
			}
			if len(f.Params) == 1 {
				fr.locals[f.Params[0].Slot] = ev.payload
			}
			pc = in.cases.at[f]
		}
	}
}

// value is x's; null for none.
func (in *instr) value(m *machine, fr *frame) Value {
	if in.x == nil {
		return Null
	}
	return in.x(m, fr)
}

// given is the event of a send, announce or raise.
func (m *machine) given(fr *frame, in *instr) event {
	name := m.eventName(in.ev(m, fr), in.pos) // before the payload, which may fail
	return event{name: name, payload: in.value(m, fr)}
}

// returns ends frame fr with result v: its caller goes on, or the move the handler was a part of.
func (m *machine) returns(fr *frame, v Value) {
	m.frames = m.frames[:len(m.frames)-1]
	m.r.putFrame(fr)
	if n := len(m.frames); n == 0 {
		if m.move.phase != handling {
			m.onward()
		}
	} else if fr.to >= 0 {
		m.frames[n-1].locals[fr.to] = v
	}
}

func (fr *frame) leaveLoop() {
	last := len(fr.iters) - 1
	fr.iters[last] = eachOf{}
	fr.iters = fr.iters[:last]
}
