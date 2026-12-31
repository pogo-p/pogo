package p

import (
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/pogo-p/pogo/internal/smt"
)

// A receive splits a handler: the machine waits, and a later step takes a case's event and runs the rest. Where it
// waits, and the locals to go on with, are a hidden machine variable: one constructor per receive point.

const waitField = "~wait" // not a P name: no program reads it

// maxPoints bounds the receive points: each is a datatype constructor and a step to check.
const maxPoints = 4096

// kont is a piece of what runs after the statement being run: resuming a receive runs them, innermost first.
type kont struct {
	block *Block // the statements after the i-th
	i     int
	loop  *WhileStmt   // run again after its body
	each  *ForeachStmt // the iterations after this one: of coll, from progress after
	coll  term
	after term
	call  *callFrame
	move  *move    // a goto, once the function running returns
	deep  *FunDecl // waiting deeper in its recursion than the proof follows: past it, only its summary runs
}

// move is a goto's rest: the with function unless it ran, then the move to target with the entry's argument; pay
// and ev are the event the with function takes.
type move struct {
	target   *StateDecl
	with     *FunDecl
	arg, pay term
	ev       string
}

// key is where frame k is, the same on every path through it.
func (k kont) key() string {
	switch {
	case k.each != nil:
		return fmt.Sprintf(" e%p", k.each)
	case k.block != nil:
		return fmt.Sprintf(" b%p:%d", k.block, k.i)
	case k.loop != nil:
		return fmt.Sprintf(" w%p", k.loop)
	case k.call != nil:
		return fmt.Sprintf(" c%p:%p", k.call.f, k.call.use.call)
	case k.move != nil:
		return fmt.Sprintf(" m%p:%p", k.move.target, k.move.with)
	case k.deep != nil:
		return " deep"
	}
	return ""
}

// keeps says k has values of its own a wait saves.
func (k kont) keeps() bool { return k.call != nil || k.move != nil || k.each != nil }

// saves are what k needs kept while waiting, by name, and their values; nil for a frame keeping nothing.
func (x *exec) saves(k kont) (ls []local, vals map[string]term) {
	switch {
	case k.call != nil: // the caller's locals; a handler's function has no caller
		if k.call.locals == nil {
			return nil, map[string]term{}
		}
		return localsOf(k.call.lsort), k.call.locals
	case k.each != nil:
		return []local{{"~coll", x.sortOf(eachColl(k.each))}, {"~at", x.progressSort(k.each)}},
			map[string]term{"~coll": k.coll, "~at": k.after}
	case k.move != nil:
		vals = map[string]term{}
		if a := x.v.s.entryArg(k.move.target); a != nil && k.move.arg != nil {
			ls, vals["~arg"] = append(ls, local{"~arg", x.v.s.of(a, k.move.target.Pos)}), k.move.arg
		}
		if p := x.v.s.payload(k.move.ev); p != nil && k.move.with != nil {
			ls, vals["~pay"] = append(ls, local{"~pay", x.v.s.of(p, k.move.target.Pos)}), k.move.pay
		}
		return ls, vals
	}
	return nil, nil
}

// restored is k with the values saves kept; with none, k without what one path has.
func (k kont) restored(vals map[string]term, sorts map[string]string) kont {
	switch {
	case k.each != nil:
		k.coll, k.after = vals["~coll"], vals["~at"]
	case k.call != nil:
		c := *k.call
		c.locals, c.lsort = vals, sorts
		k.call = &c
	case k.move != nil:
		mv := *k.move
		mv.arg, mv.pay = vals["~arg"], vals["~pay"]
		k.move = &mv
	}
	return k
}

// callFrame is a function call: once it returns, its caller goes on with its own locals.
type callFrame struct {
	f       *FunDecl
	use     *callUse // nil: the call sits inside a larger expression, where resuming can't go on
	locals  map[string]term
	lsort   map[string]string
	summary bool // a recursive call, run as what it may do: not entered, its result arbitrary
}

type useKind int

const (
	useDrop useKind = iota + 1
	useAssign
	useReturn
)

// callUse is what a statement does with its call's result.
type callUse struct {
	kind useKind
	call Expr // the call; nil for a handler's own function
	lhs  Expr // assigned
}

// retTy is the return type of the function running: the innermost call's.
func (x *exec) retTy() *ty {
	for i := len(x.frames) - 1; i >= 0; i-- {
		if c := x.frames[i].call; c != nil {
			if c.f.Ret == nil {
				return nil
			}
			return x.v.s.ty(c.f.Ret)
		}
	}
	return nil
}

// dropped is the use of a call whose result nothing takes.
var dropped = &callUse{kind: useDrop}

func (x *exec) push(f kont) int {
	x.frames = append(x.frames, f)
	return len(x.frames) - 1
}

// pop drops the frames from the n-th on.
func (x *exec) pop(n int) { x.frames = x.frames[:n] }

// block runs b's statements from the from-th.
func (x *exec) block(st *sstate, b *Block, from int) (fall *sstate, exits []exit) {
	fall = st
	for i := from; i < len(b.Stmts) && fall != nil; i++ {
		n := x.push(kont{block: b, i: i})
		var ex []exit
		fall, ex = x.stmt(fall, b.Stmts[i])
		x.pop(n)
		exits = append(exits, ex...)
	}
	return fall, exits
}

// recvPoint is where a machine waits, reached in a handler of state through frames: receive recv, or somewhere in
// recursive function rec, at pos, for the events takes; saved are the locals of each function on the way,
// innermost first.
type recvPoint struct {
	m      *MachineDecl
	state  *StateDecl
	recv   *ReceiveStmt
	rec    *FunDecl
	pos    Pos
	takes  []string
	some   []string // of takes, what only some of rec's receives take: each wait keeps whether its own does
	frames []kont
	saved  [][]local
	k      int
	world  int // the machines of the world it is in; 0 for the unbounded one
}

type local struct{ name, sort string }

func (p *recvPoint) String() string {
	in := ""
	if p.rec != nil {
		in = " inside " + p.rec.Name
	}
	return fmt.Sprintf("%s.%s receive%s at %d:%d", p.m.Name, p.state.Name, in, p.pos.Line, p.pos.Col)
}

func (p *recvPoint) ctor() string { return sym("wait", p.m.Name, strconv.Itoa(p.k)) }

// holds says w, a wait field's value, is of p.
func (p *recvPoint) holds(w term) term { return app("(_ is "+p.ctor()+")", w) }

// awaits says w, a wait field's value, is of p, in a receive that takes ev.
func (p *recvPoint) awaits(w term, ev string) term {
	switch {
	case !slices.Contains(p.takes, ev):
		return smtFalse
	case slices.Contains(p.some, ev):
		return and(p.holds(w), app(p.takesField(ev), w))
	}
	return p.holds(w)
}

// always says every receive waiting at p takes ev.
func (p *recvPoint) always(ev string) bool {
	return slices.Contains(p.takes, ev) && !slices.Contains(p.some, ev)
}

func (p *recvPoint) field(n int) string {
	return sym("wait", p.m.Name, strconv.Itoa(p.k), strconv.Itoa(n))
}

func (p *recvPoint) takesField(ev string) string {
	return sym("wait", p.m.Name, strconv.Itoa(p.k), "takes", ev)
}

// value is a wait at p that saves vals. Which of p.some its receive takes is open, anew for each wait.
func (p *recvPoint) value(q *query, vals []term) term {
	for _, ev := range p.some {
		vals = append(vals, q.fresh("Bool", "takes "+ev))
	}
	if len(vals) == 0 {
		return atom(p.ctor())
	}
	return app(p.ctor(), vals...)
}

// varNames are the P variables of vars, sorted: not the hidden wait.
func varNames[V any](vars map[string]V) []string {
	return slices.DeleteFunc(slices.Sorted(maps.Keys(vars)), func(f string) bool { return f == waitField })
}

func noWait(m *MachineDecl) term { return con("nowait", m.Name) }

// notWaiting says machine r, of kind m, isn't waiting in a receive.
func notWaiting(g *globals, m *MachineDecl, r term) term {
	if w, ok := g.fields[m][waitField]; ok {
		return eq(sel(w, r), noWait(m))
	}
	return smtTrue
}

// waitsFor are the events that a machine of kind m takes in the receive it is in, as v, its wait field's value in a model, says;
// nil if it is in none.
func (s *sorts) waitsFor(m *MachineDecl, v smt.Sexp) []string {
	head, args := v, []smt.Sexp(nil)
	if v.IsList {
		head, args = v.List[0], v.List[1:]
	}
	for _, p := range s.recvs.list {
		if p.m != m || bare(p.ctor()) != bare(head.Atom) {
			continue
		}
		evs := []string{}
		for _, ev := range p.takes {
			if i := slices.Index(p.some, ev); i < 0 || isTrue(args[len(args)-len(p.some)+i]) {
				evs = append(evs, ev)
			}
		}
		return evs
	}
	return nil
}

// awaited is an event that a machine of kind m may wait for.
type awaited struct {
	m  *MachineDecl
	ev string
}

func (a awaited) name() string { return sym("awaits", a.m.Name, a.ev) }

// awaits defines a's function: whether a wait field's value is of a receive that takes the event.
func (s *sorts) awaits(a awaited) string {
	w := atom("w")
	var at []term
	for _, p := range s.recvs.list {
		if p.m == a.m {
			at = append(at, p.awaits(w, a.ev))
		}
	}
	return "(define-fun " + a.name() + " ((" + w.text + " " + sym("W", a.m.Name) + ")) Bool " + or(at...).String() + ")"
}

// waitsIn is e in st, over the kinds of machine that e's may be.
func (x *exec) waitsIn(st *sstate, e *WaitingExpr) term {
	r := x.expr(st, e.X)
	var in []term
	for _, m := range x.v.s.c.kindsOf(x.v.prog.tys[e.X]) {
		if m.Spec || !x.v.s.receives(m) {
			continue
		}
		w := sel(st.fieldsAt(m, waitField), r)
		is := not(eq(w, noWait(m)))
		if e.Event != "" {
			a := awaited{m, e.Event}
			x.v.s.awaited.add(a.name(), a)
			is = app(a.name(), w)
		}
		in = append(in, and(x.v.kindIs(r, m), is))
	}
	return x.v.folded(or(in...))
}

// receives says whether machine m may receive: some function it or any machine can run has a receive.
func (s *sorts) receives(m *MachineDecl) bool {
	if s.recvIn == nil {
		s.recvIn = map[*MachineDecl]bool{}
		global := false
		for _, f := range s.prog.Funs {
			global = global || f.Body != nil && hasReceive(f.Body)
		}
		for _, m := range s.machines() {
			in := global
			for _, f := range m.Funs {
				in = in || f.Body != nil && hasReceive(f.Body)
			}
			for _, st := range m.States {
				for _, f := range []*FunDecl{st.Entry, st.Exit} {
					in = in || f != nil && f.Body != nil && hasReceive(f.Body)
				}
				for _, t := range st.transitions() {
					in = in || t.Fun != nil && t.Fun.Body != nil && hasReceive(t.Fun.Body)
				}
			}
			s.recvIn[m] = in
		}
	}
	return s.recvIn[m]
}

func hasReceive(s Stmt) bool {
	found := false
	eachStmt(s, func(s Stmt) {
		_, ok := s.(*ReceiveStmt)
		found = found || ok
	})
	return found
}

// point is the receive point with key, made by mk the first time.
func (s *sorts) point(key string, mk func() *recvPoint) *recvPoint {
	if k, ok := s.recvs.idx[key]; ok {
		return s.recvs.list[k]
	}
	p := mk()
	if len(s.recvs.list) >= maxPoints {
		panic(unsupported(p.pos, "a program whose receives are reached in more than %d ways", maxPoints))
	}
	p.k, _ = s.recvs.add(key, p)
	return p
}

// resumes are the handlers that resume a machine waiting at p, one per event its cases take.
func (p *recvPoint) resumes() []handler {
	var out []handler
	for _, ev := range p.takes {
		if ev != nullEvent { // never sent
			out = append(out, handler{m: p.m, s: p.state, ev: ev, wait: p})
		}
	}
	return out
}

// waits are machine m's wait constructors: not waiting, then one per receive point, holding its saved locals.
func (s *sorts) waits(m *MachineDecl) []string {
	out := []string{"(" + noWait(m).text + ")"}
	for _, p := range s.recvs.list {
		if p.m != m {
			continue
		}
		fs := []string{p.ctor()}
		n := 0
		for _, fn := range p.saved {
			for _, l := range fn {
				fs = append(fs, "("+p.field(n)+" "+l.sort+")")
				n++
			}
		}
		for _, ev := range p.some {
			fs = append(fs, "("+p.takesField(ev)+" Bool)")
		}
		out = append(out, "("+strings.Join(fs, " ")+")")
	}
	return out
}

// localsOf are a function's locals, by name.
func localsOf(lsort map[string]string) []local {
	var out []local
	for _, n := range slices.Sorted(maps.Keys(lsort)) {
		out = append(out, local{n, lsort[n]})
	}
	return out
}

// suspend is st waiting in receive r: the handler ends, the locals saved to resume with.
func (x *exec) suspend(st *sstate, r *ReceiveStmt) *sstate {
	return x.wait(st, recvPoint{recv: r, pos: r.Pos, takes: r.takes()})
}

// takes are the events r has a case for.
func (r *ReceiveStmt) takes() []string {
	var out []string
	for _, c := range r.Cases {
		out = append(out, c.Events...)
	}
	return out
}

// wait is st with its machine waiting at point at (its place only): what runs next is x.frames.
func (x *exec) wait(st *sstate, at recvPoint) *sstate {
	if x.self == nil || x.self.Spec {
		panic(unsupported(at.pos, "a receive outside a machine"))
	}
	world := len(x.v.domain(sortM)) // worlds of different sizes unroll differently: their points are their own
	key := fmt.Sprintf("%d %p %p %p", world, x.state, at.recv, at.rec)
	saved := [][]local{localsOf(st.lsort)}
	frames := []map[string]term{st.locals}
	bare := make([]kont, len(x.frames))
	for j := len(x.frames) - 1; j >= 0; j-- {
		f := x.frames[j]
		if f.call != nil && f.call.use == nil {
			panic(unsupported(at.pos, "a receive in a function called inside an expression"))
		}
		key += f.key()
		bare[j] = f.restored(nil, nil)
		if f.keeps() {
			ls, vals := x.saves(f)
			saved, frames = append(saved, ls), append(frames, vals)
		}
	}
	p := x.v.s.point(key, func() *recvPoint {
		at.m, at.state, at.frames, at.saved, at.world = x.self, x.state, bare, saved, world
		return &at
	})
	// The point's layout, as first seen: a local it lacks is a case's, dead once its case ended; one it has and
	// this path lacks is too, and anything will do.
	var vals []term
	for i, fn := range p.saved {
		for _, l := range fn {
			v, ok := frames[i][l.name]
			if !ok {
				v = x.q.fresh(l.sort, l.name)
			}
			vals = append(vals, v)
		}
	}
	out := st.clone(st.pc)
	out.mfields[waitField] = p.value(x.q, vals)
	return out
}

// waiting says label l is in flight to a machine waiting at h.wait, in a receive that takes it: or if h halts, that doesn't.
func (h handler) waiting(g *globals, l term) term {
	w := sel(g.fields[h.m][waitField], targetOf(l))
	takes := h.wait.awaits(w, h.ev)
	if h.halt {
		takes = and(h.wait.holds(w), not(takes))
	}
	return and(at(g, h.m, h.s, l, isEvent(l, h.ev)), takes)
}

// resumeAt runs st, waiting in p, on from the case taking ev (with payload pay): its fall-through end; the paths
// leaving the handler go to x.leaves.
func (x *exec) resumeAt(st *sstate, p *recvPoint, ev string, pay term) *sstate {
	w := st.mfields[waitField]
	st.mfields[waitField] = noWait(p.m)
	from := st.clone(st.pc) // it has no locals yet
	locals := make([]map[string]term, len(p.saved))
	lsorts := make([]map[string]string, len(p.saved))
	var kept []term
	for i, fn := range p.saved {
		locals[i], lsorts[i] = map[string]term{}, map[string]string{}
		for _, l := range fn {
			lsorts[i][l.name] = l.sort
			locals[i][l.name] = x.q.define(l.sort, l.name, app(p.field(len(kept)), w))
			kept = append(kept, locals[i][l.name])
		}
	}
	frames := slices.Clone(p.frames)
	fi := 1
	returns := make([]func(), len(frames)) // each call frame's function, on the stack until it returns
	for j := len(frames) - 1; j >= 0; j-- {
		f := frames[j]
		if f.deep != nil {
			x.deepened(f.deep)
		}
		if !f.keeps() {
			continue
		}
		frames[j] = f.restored(locals[fi], lsorts[fi])
		fi++
		if f.call != nil && !f.call.summary {
			returns[j] = x.enter(f.call.f)
		}
	}
	st.locals, st.lsort = locals[0], lsorts[0]
	x.frames = frames
	var fall *sstate
	var exits []exit
	if p.rec != nil { // somewhere in the recursion: it changes what it may, then waits again or returns
		var w2 *sstate
		fall, w2 = x.summary(st, x.v.modifiedIn(p.rec.Body, true), p.pos)
		w2.mfields[waitField] = p.value(x.q, kept)
		x.leaves = append(x.leaves, w2)
	} else {
		cs := receiveCase(p.recv, ev)
		if len(cs.Fun.Params) == 1 {
			prm := cs.Fun.Params[0]
			t := x.v.s.ty(prm.Type)
			st.lsort[prm.local()] = x.v.s.of(t, p.pos)
			st.locals[prm.local()] = x.passed(st, pay, ev, t, p.pos)
		}
		x.declare(st, cs.Fun.Body)
		fall, exits = x.stmt(st, cs.Fun.Body)
	}
	for j := len(frames) - 1; j >= 0; j-- {
		f := frames[j]
		x.frames = frames[:j]
		switch {
		case f.block != nil:
			if fall != nil {
				var ex []exit
				fall, ex = x.block(fall, f.block, f.i+1)
				exits = append(exits, ex...)
			}
		case f.each != nil: // its body ended: break leaves it, the rest goes on with the next element
			next, after, keep := split(fall, exits)
			if m := x.merge(next); m != nil {
				f2, ex := x.eachFrom(m, f.each, f.coll, f.after)
				if f2 != nil {
					after = append(after, f2)
				}
				keep = append(keep, ex...)
			}
			fall, exits = x.merge(after), keep
		case f.loop != nil: // its body ended: break leaves it, the rest runs it again
			again, after, keep := split(fall, exits)
			if m := x.merge(again); m != nil {
				f2, ex := x.while(m, f.loop)
				if f2 != nil {
					after = append(after, f2)
				}
				keep = append(keep, ex...)
			}
			fall, exits = x.merge(after), keep
		case f.call != nil:
			c := f.call
			if returns[j] != nil {
				returns[j]()
			}
			var out *sstate
			var ret term
			if c.summary { // the recursive call returns, its result arbitrary
				out = fall
				if c.f.Ret != nil {
					ret = x.q.fresh(x.v.s.of(x.v.s.ty(c.f.Ret), p.pos), c.f.Name)
				}
			} else {
				out, ret = x.returned(c.f, fall, exits, p.pos)
			}
			exits = nil
			if out != nil {
				x.framed(from, out, x.v.modifiedIn(c.f.Body, true), p.pos)
				out.locals, out.lsort = c.locals, c.lsort
				switch c.use.kind {
				case useAssign:
					x.assign(out, c.use.lhs, x.convert(out, ret, x.v.prog.tys[c.use.call], x.v.prog.tys[c.use.lhs], c.use.call.pos()))
				case useReturn:
					exits, out = []exit{{st: out, ret: x.convert(out, ret, x.v.prog.tys[c.use.call], x.retTy(), c.use.call.pos())}}, nil
				case useDrop:
				}
			}
			fall = out
		case f.move != nil:
			if fall = x.moveOn(fall, f.move, p.pos); fall != nil {
				exits = append(exits, exit{st: fall, leave: true})
			}
			fall = nil
		case f.deep != nil: // what goes on after it, or waits in it, is the summary's
			fall, x.leaves = nil, nil
		}
	}
	for _, e := range exits { // left the handler, outside any call
		x.leaves = append(x.leaves, e.st)
	}
	return fall
}

func receiveCase(r *ReceiveStmt, ev string) RecvCase {
	for _, c := range r.Cases {
		if slices.Contains(c.Events, ev) {
			return c
		}
	}
	panic(internalAt(r.Pos, "no case takes %s", ev))
}
