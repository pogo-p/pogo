package p

import (
	"cmp"
	"fmt"
	"slices"
	"strings"
	"sync"

	"github.com/pogo-p/pogo/internal/smt"
)

// A trace is the solver's model of the encoding; replay re-runs it in the interpreter, step by step as the verifier
// takes them (messages in any order, as P's verifier assumes; a goto's entry as its own step), and checks every state
// against the model's. Pure functions without a body, and the choices the code leaves open, come from the model.

// replayStop stops a replay: the code does something a replay can't run, or the model disagrees with the
// interpreter.
type replayStop string

// proofOnly stops a replay at an expression only the verifier can evaluate (a quantifier, a field read through a
// machine reference).
type proofOnly string

// message is a sent event to machine to (an ID); n is its label's action count, as the model numbers sends and gotos.
type message struct {
	to int
	ev event
	n  int64
}

func (a message) is(b message) bool {
	return a.to == b.to && a.n == b.n && a.ev.name == b.ev.name && Equal(a.ev.payload, b.ev.payload)
}

// goingTo is a goto taken but whose entry hasn't run: the state, and its entry's argument.
type goingTo struct {
	s   *StateDecl
	arg Value
}

// halted is the state a machine that halted goes to, and never enters.
var halted = &StateDecl{Name: "(halted)"}

// made is a choice the model makes at a position.
type made struct {
	at Pos
	v  Value
}

// varOf is a variable of a machine or monitor.
type varOf struct {
	m    *machine
	slot int
}

// replaying is a replay's network and what it reads from the model: the step's choices on the path taken, in order,
// and the values of pure functions without a body.
type replaying struct {
	v       *verifier // the world's, as the model names things
	s       *smt.Solver
	p       printer
	ty      func(Type) *ty
	made    []made
	pures   map[string]Value
	mu      *sync.Mutex // explicit search: the workers share pures and the solver
	sent    []message
	flying  []message
	by      map[int64]origin                              // a trace's: where the message of each count comes from, if known; else nil
	early   string                                        // of a trace: the first message taken before one that P takes first
	pending map[int]goingTo                               // by machine ID
	count   int64                                         // the step's next label's action count
	fault   string                                        // the program's failure that stopped the last step
	pick    func(n int) int                               // explicit search: which of n alternatives a choice takes, instead of the model's
	lookup  func(name string, args []Value) (Value, bool) // a fixed world's pure functions without a body, not the model's
	limit   *intLimit                                     // a check's world's, else nil
	ran     map[int]bool                                  // the machines, by ID, that took a step
	news    map[int]bool                                  // those a new made
	stale   map[varOf]MachineV                            // the variables that held a machine before the new that made it
	known   map[int]bool                                  // the machines the run read so far; nil in the explicit search, which makes none
	// explicit search, per choice of the step: whether the run read its value. A choice whose value is never read
	// can't change the run, so its other alternatives are skipped.
	used   []bool
	unread []unread
	// explicit search: entering a state without entry code is no step
	skipIdle bool
	// guarded's syntax, per expression: the && nodes it builds and which subexpressions read a bound variable
	ands      map[[2]Expr]Expr
	mentioned map[mention]bool
}

// unread is a local that holds the step's choice k, which nothing has read.
type unread struct {
	fr      *frame
	slot, k int
}

// settle lets go of the choice in fr's local slot, if it holds one: it is read, or else overwritten.
func (rp *replaying) settle(fr *frame, slot int, read bool) {
	for i, u := range rp.unread {
		if u.fr == fr && u.slot == slot {
			rp.used[u.k] = read
			rp.unread = slices.Delete(rp.unread, i, i+1)
			return
		}
	}
}

// origin is a message's place among those that machine from sent.
type origin struct {
	from int // its ID; 0: not known
	n    int64
}

// send records ev sent by machine from to machine to, under the next action count.
func (rp *replaying) send(from, to int, ev event) {
	msg := message{to, ev, rp.count}
	rp.count++
	rp.sent, rp.flying = append(rp.sent, msg), append(rp.flying, msg)
	if rp.by != nil {
		rp.by[msg.n] = origin{from, msg.n}
	}
}

// land takes flying[at] off the network for m, about to react to it.
func (rp *replaying) land(m *machine, at int) {
	if rp.by == nil {
		rp.flying = slices.Delete(rp.flying, at, at+1)
		return
	}
	if rp.early == "" {
		rp.early = rp.overtakes(m, at)
	}
	msg := rp.flying[at]
	rp.flying = slices.Delete(rp.flying, at, at+1)
	taken := rp.by[msg.n]
	for _, o := range slices.Backward(rp.flying) {
		switch by := rp.by[o.n]; {
		case !sameContent(o, msg):
		case by.from != taken.from: // P may have given m this one
			delete(rp.by, o.n)
		case by.n < taken.n: // P gives m the first of equal ones, so a later one is left
			rp.by[o.n], taken = taken, by
		}
	}
	rp.drops(m, func(by origin) bool { return by.from != taken.from || by.n < taken.n })
}

// drops forgets the messages that m ignores and P came past on the way to the event m takes: it dropped them.
func (rp *replaying) drops(m *machine, past func(origin) bool) {
	for _, o := range rp.flying {
		if o.to == m.id && m.queued(o.ev.name) == Ignore && past(rp.by[o.n]) {
			delete(rp.by, o.n)
		}
	}
}

// takeNull has m take the null event, which P gives it once it came past its whole inbox.
func (rp *replaying) takeNull(m *machine) {
	rp.drops(m, func(origin) bool { return true })
	m.reacts(nullTaken, Pos{})
}

// overtakes says which message P gives m before flying[at], as the same machine sent it first; "" if none that it knows of.
func (rp *replaying) overtakes(m *machine, at int) (first string) {
	for _, msg := range rp.flying {
		if !sameContent(msg, rp.flying[at]) {
			continue
		}
		by := rp.by[msg.n]
		if by.from == 0 {
			return ""
		}
		i := slices.IndexFunc(rp.flying, func(o message) bool {
			b := rp.by[o.n]
			return o.to == m.id && b.from == by.from && b.n < by.n && m.queued(o.ev.name) == Do
		})
		if i < 0 {
			return ""
		}
		first = cmp.Or(first, fmt.Sprintf("%s takes %s before %s, which %s sent first", m, evString(msg.ev), evString(rp.flying[i].ev),
			m.r.machines[by.from-1]))
	}
	return first
}

// choice is the model's next choice at pos on the path taken.
func (rp *replaying) choice(pos Pos) Value {
	if rp.pick != nil {
		panic(replayStop("the explicit search can't enumerate the values at " + pos.String()))
	}
	i := slices.IndexFunc(rp.made, func(c made) bool { return c.at == pos })
	if i < 0 {
		panic(replayStop("the model makes no choice at " + pos.String()))
	}
	v := rp.made[i].v
	rp.made = slices.Delete(rp.made, i, i+1)
	return v
}

// create is the machine the model's new at e gives. In the model that is any of the kind, as all are there from the start:
// the replay stops where a run could not have made it then.
func (rp *replaying) create(r *run, e *NewExpr, payload Value) Value {
	if rp.pick != nil || e.M == nil {
		panic(replayStop("it creates a machine"))
	}
	mv, ok := rp.choice(e.Pos).(MachineV)
	if !ok {
		panic(replayStop("the model's new at " + e.String() + " gives no machine"))
	}
	refers := func(v Value) bool { return slices.Contains(machinesIn(nil, v), mv.ID) }
	start, waits := rp.pending[mv.ID]
	why := ""
	switch {
	case rp.news[mv.ID]:
		why = "an earlier new made"
	case rp.ran[mv.ID] || !waits || start.s != r.machines[mv.ID-1].decl.Start:
		why = "already ran"
	case slices.ContainsFunc(slices.Concat(rp.sent, rp.flying), func(msg message) bool { return msg.to == mv.ID || refers(msg.ev.payload) }):
		why = "an earlier event went to or carried"
	case rp.known[mv.ID] || rp.awaits(mv.ID, refers):
		why = "the run knew before"
	}
	if why != "" {
		panic(replayStop(fmt.Sprintf("new at %s gives %s, which %s", e.Pos, mv, why)))
	}
	rp.news[mv.ID] = true
	rp.pending[mv.ID] = goingTo{start.s, payload} // the model's start may take another
	for _, m := range slices.Concat(r.machines, r.monitors) {
		for i, v := range m.vars {
			if refers(v) {
				rp.stale[varOf{m, i}] = mv
			}
		}
	}
	return mv
}

// awaits says another machine than id is about to enter a state with an argument that refers to it.
func (rp *replaying) awaits(id int, refers func(Value) bool) bool {
	for other, g := range rp.pending {
		if other != id && refers(g.arg) {
			return true
		}
	}
	return false
}

// reads is the variable of m at slot, read by the run. It stops where that held a machine before the new that made it.
func (rp *replaying) reads(m *machine, slot int) Value {
	if mv, ok := rp.stale[varOf{m, slot}]; ok {
		panic(replayStop(fmt.Sprintf("it reads %s.%s, which held %s before a new made it", m, m.decl.fields[slot], mv)))
	}
	return rp.saw(m.vars[slot])
}

// saw is v, whose machines the run knows from now on.
func (rp *replaying) saw(v Value) Value {
	if rp.known == nil {
		return v
	}
	for _, id := range machinesIn(nil, v) {
		rp.known[id] = true
	}
	return v
}

// picked is the explicit search's pick, read unless lazily says otherwise.
func (rp *replaying) picked(n int) int {
	rp.used = append(rp.used, true)
	return rp.pick(n)
}

func (rp *replaying) bool(pos Pos) BoolV {
	if rp.pick != nil {
		return rp.picked(2) == 1
	}
	b, ok := rp.choice(pos).(BoolV)
	if !ok {
		panic(replayStop("the model's $ at " + pos.String() + " isn't a bool"))
	}
	return b
}

// index is which of n alternatives (from, or 0..n-1 when from is nil) the model chose at pos.
func (rp *replaying) index(from []Value, n int, pos Pos) int {
	if rp.pick != nil {
		return rp.picked(n)
	}
	v := rp.choice(pos)
	i := -1
	if from != nil {
		i = slices.IndexFunc(from, func(x Value) bool { return Equal(x, v) })
	} else if k, ok := v.(IntV); ok && 0 <= k && int(k) < n {
		i = int(k)
	}
	if i < 0 {
		panic(replayStop(fmt.Sprintf("the model's choose at %s gives %s, which isn't one of the choices", pos, v)))
	}
	return i
}

// pure is the model's value of pure function d, which has no body, at args.
func (rp *replaying) pure(d *PureDecl, args []Value) Value {
	if rp.lookup != nil {
		if v, ok := rp.lookup(d.Name, args); ok {
			return v
		}
		if rp.s == nil || !slices.ContainsFunc(args, holdsNull) { // a search's tables leave null out: the model says
			panic(replayStop(fmt.Sprintf("pure %s has no value at %v in this world", d.Name, args)))
		}
	}
	if rp.mu != nil {
		rp.mu.Lock()
		defer rp.mu.Unlock()
	}
	ts := make([]term, len(args))
	for i, a := range args {
		var ok bool
		if ts[i], ok = rp.term(rp.ty(d.Params[i].Type), a, d.Pos); !ok {
			panic(replayStop(fmt.Sprintf("pure %s gets %s, which a replay can't ask the solver about", d.Name, a)))
		}
	}
	t := rp.v.pureTerm(d, ts).String()
	if v, ok := rp.pures[t]; ok {
		return v
	}
	vs, err := rp.s.Values([]string{t})
	if err != nil {
		panic(replayStop(err.Error()))
	}
	v := rp.p.value(vs[0])
	if total(v) {
		panic(replayStop(fmt.Sprintf("pure %s is %s in the model, which no P value is", d.Name, v)))
	}
	rp.pures[t] = Copy(v) // shared: a run changing it must clone it
	return rp.pures[t]
}

// holdsNull says v is null or a set holding it.
func holdsNull(v Value) bool {
	s, ok := v.(*SetV)
	return v == Null || ok && s.Has(Null)
}

// term is a, of type t, as the solver's term: the world's machines, sets of them, and what has no machine in it.
func (rp *replaying) term(t *ty, a Value, pos Pos) (term, bool) {
	if m, ok := a.(MachineV); ok {
		return mref(m.ID - 1), true
	}
	set, ok := a.(*SetV)
	if !ok || t.kind != kSet || !rp.v.isMachine(t.elem) {
		return rp.v.s.valueTerm(t, a, pos)
	}
	bits := 0
	for _, e := range set.Elems() {
		switch e := e.(type) {
		case MachineV:
			bits |= 1 << (e.ID - 1)
		case NullV:
			bits |= 1 << len(rp.p.machines)
		default:
			return nil, false
		}
	}
	return subset(bits), true
}

// replay re-runs a trace in the interpreter: steps run handlers hs with labels, from and to the model's states raws,
// in a world of kinds. It returns the run, in the last state, when every state matches the model's; else what
// doesn't, or why it can't run, with the run too when the program fails in the last step.
func (u *unrolling) replay(s *smt.Solver, kinds []*MachineDecl, hs []int, labels []smt.Sexp, unstarted *rawState,
	raws []*rawState) (*run, string, error) {
	p := u.v.s.printer(kinds, 1) // as the interpreter numbers them
	made, err := u.made(s, hs, p)
	if err != nil {
		return nil, "", err
	}
	params, _, _, err := u.v.testParams(s, p)
	if err != nil {
		return nil, "", err
	}
	rp := &replaying{v: u.v, s: s, p: p, ty: u.v.s.ty, pures: map[string]Value{},
		ran: map[int]bool{}, news: map[int]bool{}, stale: map[varOf]MachineV{}, known: map[int]bool{}}
	r := rp.newRun(u.v.prog, params)
	for _, m := range kinds {
		r.create(m, Null)
	}
	for _, sp := range u.v.s.specs() {
		r.monitor(sp)
	}
	model := cmp.Or(unstarted, raws[0]).model(p, kinds)
	if why := model.load(r); why != "" {
		return nil, why, nil
	}
	rp.sent, rp.flying, rp.pending, rp.by = model.sent, model.flying, model.pending, map[int64]origin{}
	if unstarted != nil {
		_, bug, why := r.startSpecs()
		if bug != nil {
			return r, rp.stops(bug), nil
		}
		if why != "" {
			return nil, why, nil
		}
		model = raws[0].model(p, kinds)
		if why := model.differs(r, rp); why != "" {
			return nil, "after the specs' start entries: " + why, nil
		}
	}
	for i, lab := range labels {
		rp.count = model.count // a step's labels count from the state before; the next state's count is further on
		h := u.hs[hs[i]]
		mv, ok := p.value(lab.List[1]).(MachineV)
		if !ok {
			return nil, "", fmt.Errorf("internal error: step %d's label targets %s", i+1, lab.List[1])
		}
		m := r.machines[mv.ID-1]
		rp.made = made[i]
		if why := rp.step(m, h, lab); why != "" {
			why = fmt.Sprintf("step %d (%s in %s): %s", i+1, m, h.s.Name, why)
			if rp.fault != "" && i == len(labels)-1 {
				return r, why, nil // the trace may break an assertion there
			}
			return nil, why, nil
		}
		model = raws[i+1].model(p, kinds)
		if why := model.differs(r, rp); why != "" {
			return nil, fmt.Sprintf("after step %d (%s in %s): %s", i+1, m, h.s.Name, why), nil
		}
	}
	return r, "", nil
}

// made reads, in one ask, the choices each step's handler made on the path it took.
func (u *unrolling) made(s *smt.Solver, hs []int, p printer) ([][]made, error) {
	var terms []term
	for i, hi := range hs {
		for _, pk := range u.picks[i][hi] {
			terms = append(terms, pk.pc, pk.term)
		}
	}
	vs, err := s.Values(texts(terms))
	if err != nil {
		return nil, err
	}
	out := make([][]made, len(hs))
	k := 0
	for i, hi := range hs {
		for _, pk := range u.picks[i][hi] {
			if isTrue(vs[k]) {
				out[i] = append(out[i], made{pk.at, p.value(vs[k+1])})
			}
			k += 2
		}
	}
	return out, nil
}

// stops notes that the program fails with bug.
func (rp *replaying) stops(bug *bugError) (why string) {
	rp.fault = bug.msg
	return "the interpreter stops: " + bug.msg
}

// step runs h on m for label lab, taking the message or goto from the network and adding what it sends: what goes
// wrong, if anything.
func (rp *replaying) step(m *machine, h choice, lab smt.Sexp) (why string) {
	defer func() {
		bug, cant := thrown(recover())
		if bug != nil {
			cant = rp.stops(bug)
		}
		why = cmp.Or(cant, why)
	}()
	if m.state != h.s {
		return fmt.Sprintf("the machine is in %s", m.state.Name)
	}
	switch waits := m.park == receiving; {
	case waits && h.wait == nil:
		return "it waits in a receive"
	case waits && m.frames[0].code.f == nil:
		return "it goes on from a receive that the trace starts in"
	case !waits && h.wait != nil:
		return "it resumes a receive that no step came to"
	}
	rp.ran[m.id] = true
	_, entering := rp.pending[m.id]
	switch {
	case h.ev == "":
		e := rp.pending[m.id]
		if !entering || e.s != h.s {
			return "it enters a state no goto took it to"
		}
		delete(rp.pending, m.id)
		rp.saw(e.arg)
		m.start(h.s.Entry, e.arg)
	case entering:
		return "it takes an event before entering its state"
	case h.ev == nullEvent:
		rp.takeNull(m)
	default:
		want := message{m.id, event{name: h.ev, payload: Null}, rp.p.count(lab)}
		if act := lab.List[2]; act.IsList {
			want.ev.payload = rp.p.value(act.List[1])
		}
		i := slices.IndexFunc(rp.flying, want.is)
		if i < 0 {
			return "it takes " + evString(want.ev) + ", which isn't in flight to it"
		}
		rp.land(m, i)
		switch {
		case h.wait != nil:
			if !m.frames[len(m.frames)-1].waitsFor(h.ev) {
				return "it takes " + evString(want.ev) + ", which its receive doesn't"
			}
			m.receives(want.ev)
		case h.s.On[h.ev].Kind != Defer:
			m.reacts(want.ev, Pos{})
		}
	}
	if m.goOn(); m.park == dead {
		return "the machine halts"
	}
	return ""
}

// newRun is a run of prog that rp plays, under params.
func (rp *replaying) newRun(prog *Program, params []Value) *run {
	prog.compiled(proving)
	return &run{prog: prog, test: &TestDecl{Params: params}, replay: rp, mode: proving, observers: map[string][]*machine{}}
}

// goesTo leaves s's entry, once m is in s, to a step of its own. With skipIdle an entry without code takes none: that step
// commutes with every other and no invariant sees it, as no goto leads to a `started` start.
func (rp *replaying) goesTo(m *machine, s *StateDecl, arg Value) {
	if rp.skipIdle && s.idleEntry() {
		return
	}
	rp.pending[m.id] = goingTo{s, arg}
	rp.count++ // the goto's label
}

// idleEntry says entering s runs no code of its own; a foreign function has no body to tell.
func (s *StateDecl) idleEntry() bool {
	return s.Entry == nil || s.Entry.Body != nil && len(s.Entry.Body.Stmts) == 0
}

// modelState is a model state as P values: each machine's and spec's state and variables, and what's in flight.
type modelState struct {
	states       []*StateDecl // machines', then specs'
	names        [][]string   // likewise, each one's variables
	vars         [][]Value
	waits        [][]string // as rawState's
	sent, flying []message
	pending      map[int]goingTo
	count        int64
}

// model reads rs as P values, the world's machines numbered as p does.
func (rs *rawState) model(p printer, kinds []*MachineDecl) *modelState {
	ms := &modelState{names: rs.names, waits: rs.waits, pending: map[int]goingTo{}, count: p.int(rs.count)}
	for n, m := range rs.decls {
		name, _ := p.ctors[bare(rs.vals[n][0].Atom)].val.(StrV)
		ms.states = append(ms.states, m.StateByName[string(name)])
		var vars []Value
		for _, v := range rs.vals[n][1:] {
			vars = append(vars, p.value(v))
		}
		ms.vars = append(ms.vars, vars)
	}
	for _, l := range rs.sent {
		if msg, ok := p.labelMessage(l); ok {
			ms.sent = append(ms.sent, msg)
		}
	}
	for _, l := range rs.flying {
		to, ok := p.value(l.List[1]).(MachineV)
		if !ok {
			continue
		}
		head, arg := l.List[2], Null
		if head.IsList {
			head, arg = head.List[0], p.value(head.List[1])
		}
		if c := p.ctors[bare(head.Atom)]; c.goTo {
			name, _ := c.val.(StrV)
			ms.pending[to.ID] = goingTo{kinds[to.ID-1].StateByName[strings.TrimPrefix(string(name), "goto ")], arg}
		} else if msg, ok := p.labelMessage(l); ok {
			ms.flying = append(ms.flying, msg)
		}
	}
	return ms
}

// labelMessage reads label l, (label to act count), as the event message it sends; false for a goto's label.
func (p printer) labelMessage(l smt.Sexp) (message, bool) {
	if !l.IsList || len(l.List) != 4 {
		return message{}, false
	}
	to, ok := p.value(l.List[1]).(MachineV)
	if !ok {
		return message{}, false
	}
	head, arg := l.List[2], Null
	if head.IsList {
		head, arg = head.List[0], p.value(head.List[1])
	}
	ev, ok := p.ctors[bare(head.Atom)].val.(EventV)
	return message{to.ID, event{name: string(ev), payload: arg}, p.count(l)}, ok
}

// count is label l's action count.
func (p printer) count(l smt.Sexp) int64 { return p.int(l.List[3]) }

func (p printer) int(v smt.Sexp) int64 {
	n, _ := p.value(v).(IntV)
	return int64(n)
}

// load sets r's machines and monitors to the model's state, or says why a replay can't start from it.
func (ms *modelState) load(r *run) string {
	for n, m := range slices.Concat(r.machines, r.monitors) {
		m.state = ms.states[n]
		for fi, f := range ms.names[n] {
			v := ms.vars[n][fi]
			if total(v) {
				return fmt.Sprintf("%s.%s starts as %s, which no P value is", m, f, v)
			}
			m.vars[slices.Index(m.decl.fields, f)] = v
		}
	}
	for n, evs := range ms.waits {
		if evs != nil {
			r.machines[n].waitAs(evs)
		}
	}
	for _, msg := range slices.Concat(ms.sent, ms.flying) {
		if total(msg.ev.payload) {
			return fmt.Sprintf("%s's payload is %s, which no P value is", evString(msg.ev), msg.ev.payload)
		}
	}
	for _, g := range ms.pending {
		if total(g.arg) {
			return fmt.Sprintf("a goto to %s carries %s, which no P value is", g.s.Name, g.arg)
		}
	}
	return ""
}

// waitAs puts m in a receive that takes evs, of no code: rules see it wait, but it can't go on.
func (m *machine) waitAs(evs []string) {
	takes := map[string]*FunDecl{}
	for _, ev := range evs {
		takes[ev] = &FunDecl{}
	}
	m.park = receiving
	m.frames = append(m.frames[:0], &frame{code: &code{ins: []instr{{op: opReceive, cases: &cases{waiting: takes}}}}})
}

// total says whether v holds a totalV, a model array no P value is.
func total(v Value) bool {
	switch v := v.(type) {
	case totalV:
		return true
	case *TupleV:
		return slices.ContainsFunc(v.Elems, total)
	case *SeqV:
		return slices.ContainsFunc(v.Elems, total)
	case *SetV:
		return slices.ContainsFunc(v.keys, total)
	case *MapV:
		return slices.ContainsFunc(v.keys, total) || slices.ContainsFunc(v.vals, total)
	}
	return false
}

// differs says where r's machines and monitors, and rp's network, differ from the model's.
func (ms *modelState) differs(r *run, rp *replaying) string {
	for n, m := range slices.Concat(r.machines, r.monitors) {
		if m.state != ms.states[n] {
			return fmt.Sprintf("%s is in %s, the model's in %s", m, m.state.Name, ms.states[n].Name)
		}
		for fi, f := range ms.names[n] {
			if v, want := m.vars[slices.Index(m.decl.fields, f)], ms.vars[n][fi]; !Equal(v, want) {
				return fmt.Sprintf("%s.%s is %s, the model's is %s", m, f, quoted(v), want)
			}
		}
	}
	if why := sameMessages(r, "in flight", rp.flying, ms.flying); why != "" {
		return why
	}
	if why := sameMessages(r, "sent", rp.sent, ms.sent); why != "" {
		return why
	}
	for id, e := range ms.pending {
		if g, ok := rp.pending[id]; !ok || g.s != e.s {
			return fmt.Sprintf("the model has %s about to enter %s", r.machines[id-1], e.s.Name)
		}
	}
	for id, e := range rp.pending {
		if _, ok := ms.pending[id]; !ok {
			return fmt.Sprintf("%s is about to enter %s, not in the model", r.machines[id-1], e.s.Name)
		}
	}
	return ""
}

// sameMessages says how the interpreter's messages (sent, or in flight) differ from the model's.
func sameMessages(r *run, what string, got, want []message) string {
	left := slices.Clone(want)
	for _, f := range got {
		i := slices.IndexFunc(left, f.is)
		if i < 0 {
			return fmt.Sprintf("%s to %s (label %d) is %s, not in the model", evString(f.ev), r.machines[f.to-1], f.n, what)
		}
		left = slices.Delete(left, i, i+1)
	}
	if len(left) > 0 {
		return fmt.Sprintf("the model has %s to %s (label %d) %s", evString(left[0].ev), r.machines[left[0].to-1], left[0].n, what)
	}
	return ""
}

// broken evaluates inv in r's state, the variables of its top-level forall bound to the model's witnesses: "" when
// it fails there, else why not.
func broken(r *run, inv *Invariant, witnesses map[string]Value) (why string) {
	defer func() {
		switch rec := recover().(type) {
		case nil:
		case proofOnly:
			why = "the interpreter can't evaluate it there: " + string(rec)
		case replayStop:
			why = "the interpreter can't evaluate it there: " + string(rec)
		case *bugError:
			why = "evaluating it there stops: " + rec.msg
		default:
			panic(rec)
		}
	}()
	m, body := r.machines[0], inv.Body
	if bound, _, premises, core := peel(body); len(bound) > 0 && len(witnesses) == len(bound) {
		for n, v := range witnesses {
			r.bind(n, v)
		}
		defer clear(r.bound)
		body = core
		for _, p := range premises {
			if !m.holds(p) {
				body = &LitExpr{V: BoolV(true)}
			}
		}
	}
	if m.holds(body) {
		return "the invariant HOLDS in the last state, so its encoding may be wrong"
	}
	return ""
}
