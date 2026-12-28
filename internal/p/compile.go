package p

import (
	"cmp"
	"fmt"
)

// A function runs as a list of instructions, an expression in it as a closure. A call of a function of the program and a
// new, inside which a machine may wait, take an instruction each: a waiting machine is its frames, positions and locals.

type opcode uint8

const (
	opDo        opcode = iota // run do
	opTick                    // nothing: a jump lands after the statements it counts
	opJump                    // go to
	opIf                      // go to if cond holds
	opUnless                  // go to if it doesn't
	opCall                    // call f with args, its result into local to
	opReturn                  // x
	opEach                    // begin to go through x's elements, at to
	opNext                    // set the next element and go to, or go on after the last
	opDone                    // forget the innermost foreach, left by a break
	opSend                    // of event ev with payload x to at: evaluate them,
	opSent                    // show the event to the specs,
	opQueue                   // and queue it
	opAnnounce                // of event ev with payload x: evaluate them,
	opAnnounced               // and show the event to the specs
	opNew                     // of create, with payload x: evaluate it,
	opMade                    // and create the machine, into local to
	opGoto                    // state, with payload x
	opRaise                   // event ev with payload x
	opHead                    // nothing: a loop's head, where a closed run stops
	opReceive                 // wait for one of cases,
	opReceived                // and go to the one whose event came
)

type (
	valueOf = func(*machine, *frame) Value
	holds   = func(*machine, *frame) bool
	effect  = func(*machine, *frame)
	setter  = func(*machine, *frame, Value)
	slotOf  = func(*machine, *frame) *Value
)

// instr is an instruction; each opcode has a use for some of the fields.
type instr struct {
	op        opcode
	to        int   // where it goes, or the local its result goes into, -1 for none
	ticks     []Pos // the statements that begin with it
	do        effect
	cond      holds
	x, at, ev valueOf
	args      []valueOf
	set       setter
	f         *FunDecl
	create    *NewExpr
	state     *StateDecl
	cases     *cases
	pos       Pos
	stmt      Stmt // what it evaluates and sets, for dead.go; nil: nothing that matters
}

// cases are a receive's: by event, and where each one's code is.
type cases struct {
	waiting map[string]*FunDecl
	at      map[*FunDecl]int
}

// mode is what code is compiled for.
type mode uint8

const (
	checking mode = iota
	proving       // verify's runs: a replay or closed run sees what it reads, chooses, sends and makes
	modes
)

type code struct {
	f      *FunDecl
	id     int // apart from the program's others
	ins    []instr
	locals int          // the function's, then temporaries
	tys    map[Expr]*ty // of the expressions made
}

// goesOn is where a frame at pc goes on: past jumps, so that branches that meet are at one place.
func (c *code) goesOn(pc int) int {
	for c.ins[pc].op == opJump { // none goes back
		pc = c.ins[pc].to
	}
	return pc
}

// compiled makes sure every function of the program has its code for as.
func (prog *Program) compiled(as mode) {
	prog.compileOnce[as].Do(func() {
		for i, f := range prog.code() {
			if f != nil && f.code[as] == nil && f.Foreign == "" {
				f.code[as] = prog.compile(f, as)
				f.code[as].id = i
			}
		}
	})
}

// formula compiles e, an expression outside the program's functions.
func (prog *Program) formula(e Expr) valueOf {
	return (&compiler{prog: prog, mode: proving, code: &code{}, has: map[Expr]bool{}}).expr(e)
}

type compiler struct {
	prog  *Program
	mode  mode
	code  *code
	due   []Pos         // the statements that begin with the next instruction
	loops []*jumps      // around the statement being compiled, the innermost last
	has   map[Expr]bool // what calls found
	temps int           // locals up to the last temporary of the statement being compiled
	deep  int           // how deep the walk is
	nest  int           // how deep the closure being made is in others
}

// jumps are a loop's break and continue statements, whose targets come later.
type jumps struct {
	breaks, continues []int
	each              bool // it is a foreach
}

func (prog *Program) compile(f *FunDecl, as mode) *code {
	c := &compiler{prog: prog, mode: as, code: &code{f: f, locals: f.Locals, tys: map[Expr]*ty{}}, temps: f.Locals, has: map[Expr]bool{}}
	c.stmt(f.Body)
	c.emit(instr{op: opReturn})
	return c.code
}

func (c *compiler) emit(in instr) int {
	in.ticks, c.due = c.due, nil
	c.code.ins = append(c.code.ins, in)
	return len(c.code.ins) - 1
}

// do is an instruction that runs f, which does what s says.
func (c *compiler) do(s Stmt, f effect) { c.emit(instr{op: opDo, do: f, stmt: s}) }

// branch is a jump to at, set later where it isn't known yet, taken where e holds (opIf) or doesn't (opUnless).
func (c *compiler) branch(op opcode, e Expr, at int) int {
	return c.emit(instr{op: op, cond: c.cond(e), to: at, stmt: &IfStmt{Cond: e}})
}

func (c *compiler) jump() int { return c.emit(instr{op: opJump}) }

// here is where the next instruction goes, for a jump to it: the statements due before it are counted first.
func (c *compiler) here() int {
	if len(c.due) > 0 {
		c.emit(instr{op: opTick})
	}
	return len(c.code.ins)
}

// land makes jumps lead here.
func (c *compiler) land(jumps ...int) {
	at := c.here()
	for _, j := range jumps {
		c.code.ins[j].to = at
	}
}

// ---- taking calls out of expressions ----

// tempName is every temporary's: no program can use it.
const tempName = "~t"

// alone says e takes an instruction of its own.
func alone(e Expr) bool {
	switch e := e.(type) {
	case *CallExpr:
		return e.Fun != nil && e.Fun.Foreign == ""
	case *NewExpr:
		return true
	}
	return false
}

// calls says e or an expression in it takes an instruction of its own.
func (c *compiler) calls(e Expr) bool {
	switch e.(type) {
	case nil, *LitExpr, *IdentExpr, *ThisExpr, *NondetExpr, *DefaultExpr:
		return false
	}
	has, known := c.has[e]
	if !known {
		has = alone(e)
		deep(&c.deep, func() { inspect1(e, func(Expr) {}, func(x Expr) { has = c.calls(x) || has }) })
		c.has[e] = has
	}
	return has
}

func (c *compiler) lowering() *lowering {
	typed := func(e, as Expr) { c.code.tys[e] = c.prog.tyIn(c.code, as) }
	return &lowering{alone: alone, within: c.calls, coins: true, typed: typed, name: func(holds Expr) *IdentExpr {
		c.temps++
		c.code.locals = max(c.code.locals, c.temps)
		return &IdentExpr{Pos: holds.pos(), Name: tempName, Kind: Local, Slot: c.temps - 1}
	}}
}

// tyIn is the type of e, an expression of the program or of its code c.
func (prog *Program) tyIn(c *code, e Expr) *ty { return cmp.Or(prog.tys[e], c.tys[e]) }

// lower compiles the calls in the expressions s evaluates itself, and gives s without them.
func (c *compiler) lower(s Stmt) Stmt {
	out, ops := operands(s)
	l := c.lowering()
	l.operands(ops)
	c.made(l.out)
	return out
}

// left compiles the calls in e, and gives e without them.
func (c *compiler) left(e Expr) Expr {
	l := c.lowering()
	e = l.expr(e)
	c.made(l.out)
	return e
}

// kept is left for an operand before one that calls: it keeps the value it has now.
func (c *compiler) kept(e Expr) Expr {
	l := c.lowering()
	e = l.freeze(l.expr(e))
	c.made(l.out)
	return e
}

// whole compiles e, a call or new, its result into local to.
func (c *compiler) whole(e Expr, to int) {
	l := c.lowering()
	e, ks := l.shallow(e)
	l.slots(ks)
	c.made(l.out)
	switch e := e.(type) {
	case *CallExpr:
		c.emit(instr{op: opCall, f: e.Fun, args: c.allOwned(e.Args), to: to, stmt: &ExprStmt{X: e}})
	case *NewExpr:
		c.closedStops(e.Pos, "it creates a machine")
		c.emit(instr{op: opNew, pos: e.Pos, x: c.payload(e.Payload), stmt: &ExprStmt{X: e.Payload}})
		if c.mode == proving {
			c.do(nil, func(m *machine, fr *frame) {
				made := m.r.replay.create(m.r, e, m.out.ev.payload)
				m.out = outgoing{}
				if to >= 0 {
					fr.locals[to] = made
				}
			})
			return
		}
		c.emit(instr{op: opMade, create: e, to: to})
	}
}

// made compiles what a lowering took out, which no statement of the program counts.
func (c *compiler) made(out []Stmt) {
	for _, s := range out {
		switch s := s.(type) {
		case *setTemp:
			if alone(s.x) {
				c.whole(s.x, s.t.Slot)
			} else {
				c.set(s.t, s.x)
			}
		case *AssignStmt:
			c.set(s.LHS, s.RHS)
		case *IfStmt:
			skip := c.branch(opUnless, s.Cond, 0)
			c.made(s.Then.(*Block).Stmts)
			c.land(skip)
		}
	}
}

// ---- statements ----

func (c *compiler) stmt(s Stmt) {
	c.due = append(c.due, s.pos())
	c.temps = c.code.f.Locals // a statement has read its temporaries before those in it begin
	deep(&c.deep, func() { c.stmt1(s) })
}

func (c *compiler) stmt1(s Stmt) {
	switch s := s.(type) {
	case *Block:
		for _, x := range s.Stmts {
			c.stmt(x)
		}
	case *IfStmt:
		skip := c.branch(opUnless, c.left(s.Cond), 0)
		c.stmt(s.Then)
		if s.Else != nil {
			end := c.jump()
			c.land(skip)
			c.stmt(s.Else)
			skip = end
		}
		c.land(skip)
	case *WhileStmt:
		start := c.jump()
		top := c.here()
		l := c.loop(s.Body, false)
		c.land(append(l.continues, start)...)
		c.head(s.Pos)
		c.branch(opIf, c.left(s.Cond), top)
		c.land(l.breaks...)
	case *ForeachStmt:
		coll := c.left(s.Coll)
		if len(s.Invariants) > 0 {
			c.closedStops(s.Pos, "its loop has invariants, which a run doesn't check")
		}
		start := c.emit(instr{op: opEach, x: c.gone(coll), pos: s.Pos, stmt: &ForeachStmt{Coll: coll}})
		top := c.here()
		l := c.loop(s.Body, true)
		c.land(append(l.continues, start)...)
		c.head(s.Pos)
		c.emit(instr{op: opNext, set: c.store(s.Item), to: top, stmt: s})
		c.land(l.breaks...)
	case *BreakStmt:
		if l := c.inner(); l != nil {
			if l.each {
				c.emit(instr{op: opDone})
			}
			l.breaks = append(l.breaks, c.jump())
		}
	case *ContinueStmt:
		if l := c.inner(); l != nil {
			l.continues = append(l.continues, c.jump())
		}
	case *ReceiveStmt:
		c.receive(s)
	case *AssertStmt:
		c.assert(s)
	case *SendStmt:
		target := s.Target
		if c.calls(s.Event) || c.calls(s.Payload) { // it fails for a null target before those run
			target = c.kept(target)
			at := c.expr(target)
			c.do(&ExprStmt{X: target}, func(m *machine, fr *frame) { m.target(at(m, fr), s.Pos) })
		} else {
			target = c.left(target)
		}
		ev, payload := c.event(s.Event, s.Payload, s.Pos)
		in := instr{op: opSend, at: c.expr(target), ev: c.expr(ev), x: c.payload(payload), pos: s.Pos,
			stmt: &SendStmt{Target: target, Event: ev, Payload: payload}}
		if c.mode == proving {
			c.do(in.stmt, func(m *machine, fr *frame) {
				m.unclosed(s.Pos, "it sends")
				to := m.target(in.at(m, fr), s.Pos)
				ev := m.given(fr, &in)
				m.r.notify(ev)
				m.r.replay.send(to, ev)
			})
			return
		}
		c.emit(in)
		c.emit(instr{op: opSent, pos: s.Pos})
		c.emit(instr{op: opQueue, pos: s.Pos})
	case *AnnounceStmt:
		c.closedStops(s.Pos, "it announces")
		ev, payload := c.event(s.Event, s.Payload, s.Pos)
		c.emit(instr{op: opAnnounce, ev: c.expr(ev), x: c.payload(payload), pos: s.Pos, stmt: &AnnounceStmt{Event: ev, Payload: payload}})
		c.emit(instr{op: opAnnounced})
	case *RaiseStmt:
		c.closedStops(s.Pos, "it raises an event")
		ev, payload := c.event(s.Event, s.Payload, s.Pos)
		c.emit(instr{op: opRaise, ev: c.expr(ev), x: c.payload(payload), pos: s.Pos, stmt: &RaiseStmt{Event: ev, Payload: payload}})
	case *AssignStmt:
		if l, ok := s.LHS.(*IdentExpr); ok && l.Kind == Local && alone(s.RHS) && c.mode == checking {
			c.whole(s.RHS, l.Slot)
			return
		}
		s = c.lower(s).(*AssignStmt)
		c.set(s.LHS, s.RHS)
	case *ExprStmt:
		if alone(s.X) {
			c.whole(s.X, -1)
			return
		}
		e := c.left(s.X)
		x := c.expr(e)
		c.do(&ExprStmt{X: e}, func(m *machine, fr *frame) { x(m, fr) })
	case *GotoStmt:
		payload := c.left(s.Payload)
		c.emit(instr{op: opGoto, state: s.Target, x: c.payload(payload), stmt: &GotoStmt{Payload: payload}})
	case *ReturnStmt:
		in := instr{op: opReturn}
		if s.X != nil {
			e := c.left(s.X)
			in.x, in.stmt = c.moved(e), &ReturnStmt{X: e}
		}
		c.emit(in)
	default:
		s = c.lower(s)
		c.do(s, c.simple(s))
	}
}

// simple is a statement with no other statement, call or new in it.
func (c *compiler) simple(s Stmt) effect {
	switch s := s.(type) {
	case *VarStmt:
		v, slots := Copy(Default(s.Type)), s.Slots // shared: the first write clones it
		if c.mode == proving {
			return func(m *machine, fr *frame) {
				for _, i := range slots {
					fr.locals[i] = v
					if m.r.replay != nil {
						m.r.replay.settle(fr, i, false)
					}
				}
			}
		}
		return func(_ *machine, fr *frame) {
			for _, i := range slots {
				fr.locals[i] = v
			}
		}
	case *InsertStmt:
		key, val, coll := c.owned(s.Key), c.payload(s.Val), c.place(s.Coll)
		return func(m *machine, fr *frame) {
			k := key(m, fr)
			var v Value
			if val != nil {
				v = val(m, fr)
			}
			m.insertInto(s, coll(m, fr), k, v)
		}
	case *RemoveStmt:
		key, coll := c.expr(s.Key), c.place(s.Coll)
		return func(m *machine, fr *frame) {
			k := key(m, fr)
			m.removeFrom(s, coll(m, fr), k)
		}
	case *AssumeStmt:
		cond := c.cond(s.Cond)
		return func(m *machine, fr *frame) {
			if !m.assumed(cond, fr) {
				if m.r.closed != nil {
					panic(pruned{})
				}
				m.fail(s.Pos, "assumption failed")
			}
		}
	case *PrintStmt:
		x := c.expr(s.X)
		return func(m *machine, fr *frame) {
			if v := x(m, fr); m.r.tracing {
				m.r.log("%s prints %s", m, v)
			}
		}
	}
	panic(fmt.Sprintf("internal error: can't compile %T", s))
}

// closedStops ends a closed run here: the handler isn't one, because of why.
func (c *compiler) closedStops(at Pos, why string) {
	if c.mode == proving {
		c.do(nil, func(m *machine, _ *frame) { m.unclosed(at, why) })
	}
}

// head is where a loop at pos begins each time round.
func (c *compiler) head(pos Pos) {
	if c.mode == proving {
		c.emit(instr{op: opHead, pos: pos})
	}
}

// gone is the collection a foreach goes through: for keys and values a set, as a closed run takes them in any order.
func (c *compiler) gone(e Expr) valueOf {
	if c.mode == proving {
		if call := builtinCall(e, builtinKeys); call != nil {
			return c.expr(call.Args[0]) // a map's elements are its keys
		}
		if call := builtinCall(e, builtinValues); call != nil {
			x := c.expr(call.Args[0])
			return func(m *machine, fr *frame) Value {
				s := &SetV{} // it may hold one twice, which going through it allows
				s.keys = shareClone(x(m, fr).(*MapV).Vals())
				return s
			}
		}
	}
	return c.expr(e)
}

// inner is the innermost loop. P allows a break or continue outside one, in a receive's case: it ends the function.
func (c *compiler) inner() *jumps {
	if len(c.loops) == 0 {
		c.emit(instr{op: opReturn})
		return nil
	}
	return c.loops[len(c.loops)-1]
}

// loop compiles a loop's body, and gives the jumps out of it.
func (c *compiler) loop(body Stmt, each bool) *jumps {
	l := &jumps{each: each}
	c.loops = append(c.loops, l)
	c.stmt(body)
	c.loops = c.loops[:len(c.loops)-1]
	return l
}

func (c *compiler) receive(s *ReceiveStmt) {
	if c.mode == proving {
		c.do(nil, func(m *machine, _ *frame) {
			m.unclosed(s.Pos, "it receives")
			panic(replayStop("it receives"))
		})
		return
	}
	cs := &cases{waiting: map[string]*FunDecl{}, at: map[*FunDecl]int{}}
	for _, x := range s.Cases {
		for _, e := range x.Events {
			cs.waiting[e] = x.Fun
		}
	}
	c.emit(instr{op: opReceive, cases: cs, pos: s.Pos})
	c.emit(instr{op: opReceived, cases: cs})
	var ends []int
	for _, x := range s.Cases { // a case shares its function's locals
		cs.at[x.Fun] = c.here()
		c.stmt(x.Fun.Body)
		ends = append(ends, c.jump())
	}
	c.land(ends...)
}

func (c *compiler) assert(s *AssertStmt) {
	ok := c.branch(opIf, c.left(s.Cond), 0) // the message's calls run only when it fails
	e := c.left(s.Msg)
	msg := c.text(e)
	var reads Stmt
	if c.mode == proving && e != nil { // a closed run keeps only what is read; to check, one failure is like another
		reads = &ExprStmt{X: e}
	}
	c.do(reads, func(m *machine, fr *frame) { m.breaks(s.Pos, whatAssertion, "assertion failed%s", msg(m, fr)) })
	c.land(ok)
}

// text is an assert's message as its failure shows it.
func (c *compiler) text(msg Expr) func(*machine, *frame) string {
	if msg == nil {
		return func(*machine, *frame) string { return "" }
	}
	x := c.expr(msg)
	return func(m *machine, fr *frame) string { return ": " + x(m, fr).String() }
}

// event compiles the calls in an event and its payload, and gives them without.
func (c *compiler) event(e, payload Expr, pos Pos) (Expr, Expr) {
	if !c.calls(payload) {
		return c.left(e), payload
	}
	e = c.kept(e) // the payload's calls don't run when it is null
	ev := c.expr(e)
	c.do(&ExprStmt{X: e}, func(m *machine, fr *frame) { m.eventName(ev(m, fr), pos) })
	return e, c.left(payload)
}

// payload is an optional expression whose value is given away; nil when there is none.
func (c *compiler) payload(e Expr) valueOf {
	if e == nil {
		return nil
	}
	return c.owned(e)
}

// set compiles l = e.
func (c *compiler) set(l, e Expr) {
	x, s := c.owned(e), &AssignStmt{LHS: l, RHS: e}
	if id, ok := l.(*IdentExpr); ok && c.mode == checking {
		slot := id.Slot
		switch id.Kind {
		case Local:
			c.do(s, func(m *machine, fr *frame) { fr.locals[slot] = x(m, fr) })
			return
		case MachineVar:
			c.do(s, func(m *machine, fr *frame) { m.vars[slot] = x(m, fr) })
			return
		case Unresolved, Constant, GlobalParam, Bound, SpecRef: // no l-value
		}
	}
	put := c.store(l)
	if set := c.lazily(l, e, put); set != nil {
		c.do(s, set)
		return
	}
	c.do(s, func(m *machine, fr *frame) { put(m, fr, x(m, fr)) })
}

// lazily is l = e, by put, where e is a choice and l a local: in the explicit search it isn't read until l is, as one never read
// can't change the run. nil for any other.
func (c *compiler) lazily(l, e Expr, put setter) effect {
	id, ok := l.(*IdentExpr)
	call, isCall := e.(*CallExpr)
	if c.mode != proving || !ok || id.Kind != Local || !isCall || call.Name != builtinChoose || call.Fun != nil || call.Pure != nil {
		return nil
	}
	xs := c.exprs(call.Args)
	return func(m *machine, fr *frame) {
		n := m.push(fr, xs)
		rp, k := m.r.replay, 0
		if rp != nil {
			k = len(rp.used) // after the args, which may choose too
		}
		put(m, fr, m.choose(m.scratch[n:], call.Pos))
		m.pop(n)
		if rp != nil && len(rp.used) > k { // it picked
			rp.used[k] = false
			rp.unread = append(rp.unread, unread{fr, id.Slot, k})
		}
	}
}
