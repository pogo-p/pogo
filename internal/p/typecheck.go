package p

import (
	"fmt"
	"maps"
	"math"
	"slices"
	"strconv"
	"strings"
)

// This file ports P's static checks (PCompiler TypeChecker): expression and statement typing, event payloads,
// handler signatures, what specs and transition/exit handlers may do, loop control and return paths.

type tyKind uint8

const (
	kNull tyKind = iota
	kBool
	kInt
	kFloat
	kString
	kEvent
	kMachine
	kAny
	kData
	kEnum
	kPerm // a machine or interface reference; perms are the events it may receive
	kSeq
	kSet
	kMap
	kTuple
	kNamed   // named tuple
	kForeign // `type T;`: name is T
)

// ty is a canonical P type: aliases are expanded.
type ty struct {
	kind  tyKind
	enum  *EnumDecl
	name  string   // kPerm: the machine or interface
	perms []string // kPerm: receivable events, sorted
	elem  *ty      // seq and set elements, map values
	key   *ty
	elems []*ty      // tuples
	names []string   // named tuples
	decl  *TupleType // where a named tuple is written as a type; nil for a value's own
}

var (
	tyNull   = &ty{kind: kNull}
	tyBool   = &ty{kind: kBool}
	tyInt    = &ty{kind: kInt}
	tyFloat  = &ty{kind: kFloat}
	tyString = &ty{kind: kString}
	tyEvent  = &ty{kind: kEvent}
	tyMach   = &ty{kind: kMachine}
	tyAny    = &ty{kind: kAny}
	tyData   = &ty{kind: kData}
)

var primTypes = map[string]*ty{
	typeInt: tyInt, typeBool: tyBool, typeFloat: tyFloat, typeString: tyString, typeEvent: tyEvent, typeMachine: tyMach,
	"any": tyAny, "data": tyData,
}

func (t *ty) String() string {
	switch t.kind {
	case kNull:
		return "null"
	case kEnum:
		return t.enum.Name
	case kPerm, kForeign:
		return t.name
	case kEvent:
		if t.name != "" {
			return t.name
		}
		return typeEvent
	case kSeq:
		return "seq[" + t.elem.String() + "]"
	case kSet:
		return "set[" + t.elem.String() + "]"
	case kMap:
		return "map[" + t.key.String() + "," + t.elem.String() + "]"
	case kTuple, kNamed:
		parts := make([]string, len(t.elems))
		for i, e := range t.elems {
			parts[i] = e.String()
			if t.kind == kNamed {
				parts[i] = t.names[i] + ":" + parts[i]
			}
		}
		return "(" + strings.Join(parts, ",") + ")"
	default:
		for n, p := range primTypes {
			if p.kind == t.kind {
				return n
			}
		}
		return "?"
	}
}

// assignable is P's IsAssignableFrom: can a variable of type to hold a value of type from.
func assignable(to, from *ty) bool {
	switch to.kind {
	case kAny:
		return true
	case kMachine:
		return from.kind == kMachine || from.kind == kNull || from.kind == kPerm
	case kEvent: // a named event type (a proof's `e: eVote`) holds only that event's labels
		return from.kind == kEvent && (to.name == "" || to.name == from.name) || from.kind == kNull && to.name == ""
	case kData:
		perms, ok := permsOf(from)
		return ok && len(perms) == 0
	case kEnum:
		return from.kind == kEnum && from.enum == to.enum
	case kPerm:
		return from.kind == kPerm && slices.Equal(to.perms, from.perms)
	case kForeign: // null is every foreign type's default
		return from.kind == kForeign && from.name == to.name || from.kind == kNull
	case kSeq, kSet:
		return from.kind == to.kind && assignable(to.elem, from.elem)
	case kMap:
		return from.kind == kMap && assignable(to.key, from.key) && assignable(to.elem, from.elem)
	case kTuple, kNamed:
		if from.kind != to.kind || len(from.elems) != len(to.elems) || !slices.Equal(to.names, from.names) {
			return false
		}
		for i := range to.elems {
			if !assignable(to.elems[i], from.elems[i]) {
				return false
			}
		}
		return true
	default: // the remaining primitives match exactly
		return to.kind == from.kind
	}
}

func sameType(a, b *ty) bool { return assignable(a, b) && assignable(b, a) }

// permsOf is P's AllowedPermissions: the events a value's machine references may receive; false when unbounded
// (machine, any), which data can't hold.
func permsOf(t *ty) ([]string, bool) {
	switch t.kind {
	case kAny, kMachine:
		return nil, false
	case kPerm:
		return t.perms, true
	case kSeq, kSet:
		return permsOf(t.elem)
	case kMap, kTuple, kNamed:
		parts := t.elems
		if t.kind == kMap {
			parts = []*ty{t.key, t.elem}
		}
		var out []string
		for _, p := range parts {
			ps, ok := permsOf(p)
			if !ok {
				return nil, false
			}
			out = append(out, ps...)
		}
		return out, true
	default:
		return nil, true
	}
}

const (
	roleExit = 1 << iota
	roleTransition
)

// funInfo is what P's Analyzer propagates from callees to callers.
// Effect bits of a function, propagated to its callers.
const (
	doesRaise = 1 << iota
	doesChangeState
	doesCreate
	doesSend
	doesReceive
	doesNondet
	doesAssert // or assumes
	doesAssign // to a machine's variable
	doesLoop
	doesRecurse

	doesOutside = doesAssert - 1 // what no proof may call, whatever runs the program
)

// unprovable says what a proof's function does that isn't computing a value, by its lowest effect bit.
var unprovable = map[int]string{
	doesRaise: "raises an event", doesChangeState: "changes state", doesCreate: "creates machines", doesSend: "sends", doesReceive: "receives",
	doesNondet: "makes a nondeterministic choice", doesAssert: "asserts or assumes", doesAssign: "assigns to a machine's variable",
	doesLoop: "loops", doesRecurse: "calls itself",
}

type funInfo struct {
	owner   *MachineDecl // nil: a global function
	roles   int
	does    int // effect bits, its own and its callees'
	callers []*FunDecl
}

type checker struct {
	prog     *Program
	allEv    []string
	mvars    map[*MachineDecl]map[string]*ty
	blind    map[*CallExpr]bool // a format, keys or values that lets no code tell machines apart
	funs     map[*FunDecl]*funInfo
	order    []*FunDecl // every function, in a stable order
	m        *MachineDecl
	f        *FunDecl
	fi       *funInfo
	vars     map[string]*ty
	ret      *ty  // the current body's return type: null in handlers and receive cases
	anyRet   bool // analysing: an error was noted about the return type
	outerRet *ty  // the enclosing function's, which decides whether raise and goto are allowed
	loops    int
	depth    int
	verifier bool // the program declares proofs: foreach also walks a map's keys
	proof    int  // inside a proof context (invariant, pure body, axiom, contract, loop invariant, assert, assume)

	proofCalls []*CallExpr // of functions, in invariants and other proof declarations
	stated     bool        // in a function's contract or loop invariant
	innerCalls []*CallExpr // of functions, in those and in the quantifiers of an assert or assume

	quants []*QuantExpr // the quantifiers being checked, innermost last
}

// inProof checks e as a bool in a proof context, where quantifiers, sent/inflight/targets/is and fields read through
// machine references are allowed.
func (c *checker) inProof(e Expr) {
	c.proof++
	defer func() { c.proof-- }()
	c.is(tyBool, e)
}

// states checks a function's contract or loop invariants.
func (c *checker) states(es []Expr) {
	defer func(was bool) { c.stated = was }(c.stated)
	c.stated = true
	for _, e := range es {
		c.try(e, func() { c.inProof(e) })
	}
}

// proofOnly rejects a proof construct outside a proof context.
func (c *checker) proofOnly(pos Pos, what string) {
	if c.proof == 0 {
		panic(errAt(pos, "%s only goes in invariants, assertions, assumptions and other proof declarations", what))
	}
}

func newChecker(prog *Program) *checker {
	return &checker{prog: prog, allEv: slices.Sorted(maps.Keys(prog.Events)), mvars: map[*MachineDecl]map[string]*ty{},
		funs: map[*FunDecl]*funInfo{}, blind: map[*CallExpr]bool{}}
}

// typecheck applies P's static rules to a resolved program.
func (prog *Program) typecheck() (err error) {
	defer catch(&err)
	c := newChecker(prog)
	pr := &prog.Proofs
	c.verifier = len(pr.Pures)+len(pr.Invariants)+len(pr.Axioms)+len(pr.Inits)+len(pr.Blocks) > 0
	prog.tys = map[Expr]*ty{}
	c.decls()
	c.binds()
	for _, m := range prog.Machines {
		c.machine(m)
	}
	for _, f := range c.order {
		c.body(f)
	}
	c.proofs()
	c.propagate()
	for _, d := range pr.Pures {
		if d.Body != nil && prog.tol == nil {
			d.verifyOnly = verifyOnly(d.Body)
		}
	}
	return nil
}

// ---- declarations ----

func (c *checker) decls() {
	for _, n := range slices.Sorted(maps.Keys(c.prog.Types)) {
		c.known(c.prog.Types[n])
	}
	for _, n := range slices.Sorted(maps.Keys(c.prog.Enums)) {
		e := c.prog.Enums[n]
		for _, v := range e.Values {
			if v > math.MaxInt32 || v < math.MinInt32 {
				c.prog.note(errAt(e.Pos, "enum %s: value %d is out of range for int", e.Name, v))
			}
		}
	}
	for _, n := range slices.Sorted(maps.Keys(c.prog.Events)) {
		if ev := c.prog.Events[n]; ev.Payload != nil {
			c.known(ev.Payload)
		}
	}
	for _, n := range slices.Sorted(maps.Keys(c.prog.Interfaces)) {
		d := c.prog.Interfaces[n]
		if d.Payload != nil {
			c.known(d.Payload)
		}
		c.events(d.Receives, d.ReceivesAt)
	}
	for _, n := range slices.Sorted(maps.Keys(c.prog.Params)) {
		c.known(c.prog.Params[n].Type)
	}
	for _, n := range slices.Sorted(maps.Keys(c.prog.Funs)) {
		c.addFun(c.prog.Funs[n], nil, 0)
	}
	for _, m := range c.prog.Machines {
		c.events(m.Receives, m.ReceivesAt)
		vars := map[string]*ty{}
		for _, v := range m.Vars {
			t := c.known(v.Type)
			for _, n := range v.Names {
				vars[n] = t
			}
		}
		c.mvars[m] = vars
		for _, n := range slices.Sorted(maps.Keys(m.Funs)) {
			c.addFun(m.Funs[n], m, 0)
		}
		for _, s := range m.States {
			c.addFun(s.Entry, m, 0)
			c.addFun(s.Exit, m, roleExit)
			for _, t := range s.transitions() {
				role := 0
				if t.Kind == Goto {
					role = roleTransition
				}
				c.addFun(t.Fun, m, role)
			}
		}
	}
}

// binds is P's bind check: a machine bound to an interface handles every event it receives and takes its payload.
func (c *checker) binds() {
	check := func(binds []Bind, pos Pos) {
		for _, b := range binds {
			m := c.prog.MachineByID[b.Name]
			if b.Iface == "" || m == nil {
				continue
			}
			c.try(m, func() {
				perm, pay := c.iface(b.Iface)
				if perm == nil {
					return // unknown: resolve reports it for the modules a test uses
				}
				if ev := missing(perm.perms, c.machineRef(m).perms); ev != "" {
					panic(errAt(pos, "receive set of %s is not a subset of receive set of %s (%s)", b.Iface, m.Name, ev))
				}
				if !assignable(c.entryPayload(m.Start), pay) {
					panic(errAt(pos, "payload type of %s is not a subtype of payload type of %s", b.Iface, m.Name))
				}
			})
		}
	}
	for _, n := range slices.Sorted(maps.Keys(c.prog.Modules)) {
		check(c.prog.Modules[n].Binds, c.prog.Modules[n].Pos)
	}
	for _, t := range c.prog.Tests {
		check(t.Binds, t.Pos)
	}
}

// iface is what `new name` stands for: an interface's receive set and payload, or for a machine name the machine's
// own; nil for neither.
func (c *checker) iface(name string) (perm, payload *ty) {
	if d := c.prog.Interfaces[name]; d != nil {
		payload = tyNull
		if d.Payload != nil {
			payload = c.typ(d.Payload)
		}
		return c.perm(d.Name, d.Receives), payload
	}
	if m := c.prog.MachineByID[name]; m != nil {
		return c.machineRef(m), c.entryPayload(m.Start)
	}
	return nil, nil
}

// missing is the first event of want that have lacks, or "".
func missing(want, have []string) string {
	for _, ev := range want {
		if !slices.Contains(have, ev) {
			return ev
		}
	}
	return ""
}

func (c *checker) events(names []string, at []Pos) {
	for i, e := range names {
		if c.prog.Events[e] == nil {
			c.prog.note(errAt(at[i], "unknown event %s", e))
		}
	}
}

// addFun registers a function or handler body; a named handler adds its role to the declared function.
func (c *checker) addFun(f *FunDecl, owner *MachineDecl, role int) {
	if f == nil {
		return
	}
	if fi := c.funs[f]; fi != nil {
		fi.roles |= role
		return
	}
	c.funs[f] = &funInfo{owner: owner, roles: role}
	c.order = append(c.order, f)
}

// try is prog.try, with the scopes as they were after an error.
func (c *checker) try(n Node, f func()) {
	saved := *c
	if !c.prog.try(n, f) {
		saved.proofCalls, saved.innerCalls = c.proofCalls, c.innerCalls
		*c = saved
	}
}

// known is t's type, or nil, when analysing, if an error was noted about it.
func (c *checker) known(t Type) (out *ty) {
	c.try(t, func() { out = c.typ(t) })
	return out
}

// typ converts a resolved type, rejecting duplicate named-tuple fields.
func (c *checker) typ(t Type) *ty {
	switch t := t.(type) {
	case *NamedType:
		switch {
		case t.Alias != nil:
			return c.typ(t.Alias)
		case t.Enum != nil:
			return &ty{kind: kEnum, enum: t.Enum}
		case t.Iface != nil:
			return c.perm(t.Iface.Name, t.Iface.Receives)
		case primTypes[t.Name] != nil:
			return primTypes[t.Name]
		}
		if c.prog.Events[t.Name] != nil {
			return &ty{kind: kEvent, name: t.Name}
		}
		c.prog.hide(c.prog.MachineByID[t.Name] == nil)
		return c.machineRef(c.prog.MachineByID[t.Name])
	case *ForeignType:
		return &ty{kind: kForeign, name: t.Name}
	case *SeqType:
		return &ty{kind: kSeq, elem: c.typ(t.Elem)}
	case *SetType:
		return &ty{kind: kSet, elem: c.typ(t.Elem)}
	case *MapType:
		return &ty{kind: kMap, key: c.typ(t.Key), elem: c.typ(t.Val)}
	case *TupleType:
		out := &ty{kind: kTuple, elems: make([]*ty, len(t.Elems))}
		if t.Names != nil {
			out.kind, out.names, out.decl = kNamed, t.Names, t
			dupField(t.Names, t.Pos)
		}
		for i, e := range t.Elems {
			out.elems[i] = c.typ(e)
		}
		return out
	}
	panic(errAt(t.pos(), "unknown type"))
}

func dupField(names []string, pos Pos) {
	seen := map[string]bool{}
	for _, n := range names {
		if seen[n] {
			panic(errAt(pos, "named tuple has field %s twice", n))
		}
		seen[n] = true
	}
}

// perm is a reference type receiving events (nil: every event).
func (c *checker) perm(name string, events []string) *ty {
	if events == nil {
		events = c.allEv
	}
	ps := slices.Clone(events)
	slices.Sort(ps)
	return &ty{kind: kPerm, name: name, perms: slices.Compact(ps)}
}

func (c *checker) machineRef(m *MachineDecl) *ty {
	if m.Spec {
		return c.perm(m.Name, []string{})
	}
	return c.perm(m.Name, m.Receives)
}

func (c *checker) evPayload(name string) *ty {
	if name == nullEvent {
		return tyNull
	}
	c.prog.hide(c.prog.Events[name] == nil)
	if ev := c.prog.Events[name]; ev != nil && ev.Payload != nil {
		return c.typ(ev.Payload)
	}
	return tyNull
}

// entryPayload is what entering s takes: its entry's parameter, or null.
func (c *checker) entryPayload(s *StateDecl) *ty {
	c.prog.hide(s == nil || c.prog.isBad(s.Entry))
	if s.Entry == nil || len(s.Entry.Params) == 0 {
		return tyNull
	}
	return c.typ(s.Entry.Params[0].Type)
}

// ---- machines ----

func (c *checker) machine(m *MachineDecl) {
	for _, s := range m.States {
		if s.Exit != nil && len(s.Exit.Params) > 0 {
			c.prog.note(errAt(s.Pos, "exit handler of state %s takes no parameters", s.Name))
		}
		if s.Null != nil && m.Spec {
			c.prog.note(errAt(s.Null.Pos, "spec %s can't handle the null event", m.Name))
		}
		c.static(s.Entry, s.Pos)
		c.static(s.Exit, s.Pos)
		for _, t := range s.transitions() {
			if t.Kind == Defer && m.Spec {
				c.prog.note(errAt(t.Pos, "spec %s can't defer events", m.Name))
			}
			c.static(t.Fun, t.Pos)
		}
		for _, e := range slices.Sorted(maps.Keys(s.On)) {
			t := s.On[e]
			c.try(t, func() { c.transPayload(t, c.evPayload(e)) })
		}
		if s.Null != nil {
			c.try(s.Null, func() { c.transPayload(s.Null, tyNull) })
		}
	}
}

// static rejects a global function as a handler: handlers run in their machine.
func (c *checker) static(f *FunDecl, pos Pos) {
	if f != nil && f.Name != "" && c.prog.Funs[f.Name] == f {
		c.prog.note(errAt(pos, "global function %s can't be a state handler", f.Name))
	}
}

func (c *checker) transPayload(t *Trans, payload *ty) {
	switch t.Kind {
	case Do:
		c.target(t.Pos, payload, t.Fun)
	case Goto:
		c.prog.hide(t.Target == nil)
		c.target(t.Pos, payload, t.Target.Entry)
		c.target(t.Pos, payload, t.Fun)
	default: // defer and ignore run no handler
	}
}

// target checks that a handler's parameter takes the event's payload (or a one-element tuple payload's element).
func (c *checker) target(pos Pos, payload *ty, f *FunDecl) {
	c.prog.hide(c.prog.isBad(f))
	if f == nil || len(f.Params) == 0 {
		return
	}
	p := c.typ(f.Params[0].Type)
	if assignable(p, payload) || payload.kind == kTuple && len(payload.elems) == 1 && assignable(p, payload.elems[0]) {
		return
	}
	panic(errAt(pos, "handler takes %s, but the event's payload is %s", p, payload))
}

// ---- bodies ----

func (c *checker) body(f *FunDecl) {
	c.f, c.fi = f, c.funs[f]
	c.m = c.fi.owner
	c.ret, c.anyRet = tyNull, false
	if c.prog.isBad(f) {
		return
	}
	if f.Ret != nil {
		if c.ret = c.known(f.Ret); c.ret == nil {
			c.ret = tyNull
			c.anyRet = true
		}
	}
	c.outerRet, c.loops = c.ret, 0
	c.vars = map[string]*ty{}
	if f.Foreign != "" { // its body is Go; a contract only constrains it
		c.prog.tellsApart = true // it may know its caller's name
		for _, p := range f.Params {
			c.vars[p.Name] = c.known(p.Type)
		}
		if f.RetName != "" && f.Ret != nil {
			c.vars[f.RetName] = c.known(f.Ret)
		}
		c.states(slices.Concat(f.Requires, f.Ensures))
		return
	}
	c.declare(f)
	c.stmt(f.Body)
	if c.ret.kind != kNull && !c.returns(f.Body) {
		c.prog.note(errAt(f.Pos, "function %s doesn't return a value on every path", f.Name))
	}
}

// declare adds a body's parameters and locals to the current scope.
func (c *checker) declare(f *FunDecl) {
	for _, p := range f.Params {
		c.vars[p.Name] = c.known(p.Type)
	}
	eachVar(f.Body, func(v *VarStmt) {
		t := c.known(v.Type)
		for _, n := range v.Names {
			c.vars[n] = t
		}
	})
}

// returns is whether every path through s returns (or ends the handler).
func (c *checker) returns(s Stmt) bool {
	return deeper(&c.depth, func() bool { return c.returnsAt(s) })
}

func (c *checker) returnsAt(s Stmt) bool {
	switch s := s.(type) {
	case *Block:
		return slices.ContainsFunc(s.Stmts, c.returns)
	case *IfStmt:
		return s.Else != nil && c.returns(s.Then) && c.returns(s.Else)
	case *ReturnStmt, *GotoStmt, *RaiseStmt:
		return true
	case *AssertStmt:
		lit, ok := s.Cond.(*LitExpr)
		return ok && lit.V == BoolV(false)
	case *ReceiveStmt:
		for _, rc := range s.Cases {
			if !c.returns(rc.Fun.Body) {
				return false
			}
		}
		return true
	}
	return false
}

func (c *checker) mismatch(pos Pos, got, want *ty) {
	panic(errAt(pos, "type mismatch: got %s, want %s%s", got, want, insteadOfNull(got, want)))
}

// insteadOfNull is the end of an error about null and a machine's own type, such as Call, in tuples too: in P only the type
// machine takes null.
func insteadOfNull(a, b *ty) string {
	if b.kind == kNull {
		a, b = b, a
	}
	if a.kind == kNull && b.kind == kPerm {
		return fmt.Sprintf("; for no machine, write default(%s)", b.name)
	}
	for i := range min(len(a.elems), len(b.elems)) {
		if s := insteadOfNull(a.elems[i], b.elems[i]); s != "" {
			return s
		}
	}
	return ""
}

// assign requires an expression's value to fit a variable or parameter of type want.
func (c *checker) assign(want *ty, e Expr) {
	c.expects(want, e)
	if got := c.expr(e); !assignable(want, got) {
		c.mismatch(e.pos(), got, want)
	}
}

// expects notes, for an editor, the named tuple type that a value is written for.
func (c *checker) expects(want *ty, e Expr) {
	if want == nil || want.decl == nil {
		return
	}
	if c.prog.tol != nil {
		c.prog.tol.wants[e.pos()] = want.decl
	}
	t, ok := e.(*TupleExpr)
	if !ok || t.Names == nil {
		return
	}
	t.As = want.decl
	for i, n := range t.Names {
		if j := slices.Index(want.names, n); j >= 0 {
			c.expects(want.elems[j], t.Elems[i])
		}
	}
}

func (c *checker) is(want *ty, e Expr) {
	if got := c.expr(e); !sameType(want, got) {
		c.mismatch(e.pos(), got, want)
	}
}

func (c *checker) stmt(s Stmt) {
	if !c.prog.isBad(s) {
		c.try(s, func() { deep(&c.depth, func() { c.stmtAt(s) }) })
	}
}

// cond checks what decides whether a statement's body runs: when analysing, the body is checked whatever is wrong here.
func (c *checker) cond(e Expr) { c.try(e, func() { c.is(tyBool, e) }) }

func (c *checker) stmtAt(s Stmt) {
	switch s := s.(type) {
	case *Block:
		for _, x := range s.Stmts {
			c.stmt(x)
		}
	case *VarStmt:
	case *AssignStmt:
		c.assign(c.lvalue(s.LHS), s.RHS)
	case *InsertStmt:
		c.insert(s)
	case *RemoveStmt:
		switch t := c.lvalue(s.Coll); t.kind {
		case kSeq:
			c.assign(tyInt, s.Key)
		case kMap:
			c.assign(t.key, s.Key)
		case kSet:
			c.assign(t.elem, s.Key)
		default:
			panic(errAt(s.Coll.pos(), "-= needs a seq, set or map, not %s", t))
		}
	case *IfStmt:
		c.cond(s.Cond)
		c.stmt(s.Then)
		if s.Else != nil {
			c.stmt(s.Else)
		}
	case *WhileStmt:
		c.cond(s.Cond)
		c.loop(s.Body)
	case *ForeachStmt:
		c.foreach(s)
	case *BreakStmt:
		if c.loops == 0 {
			panic(errAt(s.Pos, "break outside a loop"))
		}
	case *ContinueStmt:
		if c.loops == 0 {
			panic(errAt(s.Pos, "continue outside a loop"))
		}
	case *ReturnStmt:
		got := tyNull
		if s.X != nil {
			c.expects(c.ret, s.X)
			got = c.expr(s.X)
		}
		c.prog.hide(c.anyRet)
		if !assignable(c.ret, got) {
			c.mismatch(s.Pos, got, c.ret)
		}
	case *AssertStmt:
		c.inProof(s.Cond)
		if s.Msg != nil {
			c.told(s.Msg)
		}
		c.fi.does |= doesAssert
	case *AssumeStmt:
		c.inProof(s.Cond)
		if s.Msg != nil {
			c.told(s.Msg)
		}
		c.fi.does |= doesAssert
	case *PrintStmt:
		c.told(s.X)
	case *SendStmt:
		if t := c.expr(s.Target); !assignable(tyMach, t) {
			c.mismatch(s.Target.pos(), t, tyMach)
		}
		c.emit(s.Event, s.Payload)
		c.fi.does |= doesSend
	case *AnnounceStmt:
		c.emit(s.Event, s.Payload)
		c.fi.does |= doesSend
	case *RaiseStmt:
		if c.outerRet.kind != kNull {
			panic(errAt(s.Pos, "raise in a function that returns a value"))
		}
		c.emit(s.Event, s.Payload)
		c.fi.does |= doesRaise
	case *GotoStmt:
		c.gotoStmt(s)
	case *ExprStmt:
		c.expr(s.X)
	case *ReceiveStmt:
		c.receive(s)
	}
}

// told checks e, a text that only people read: a machine's name in it changes nothing.
func (c *checker) told(e Expr) {
	c.inText(e)
	c.is(tyString, e)
}

// inText notes the calls whose value only becomes part of the text e: compared, a text could decide what else runs.
func (c *checker) inText(e Expr) {
	deep(&c.depth, func() {
		c.inAnyOrder(e)
		switch e := e.(type) {
		case *BinaryExpr:
			if e.Op == "+" {
				c.inText(e.X)
				c.inText(e.Y)
			}
		case *CallExpr:
			if e.Name == builtinFormat && e.Fun == nil && e.Pure == nil {
				c.blind[e] = true
				for _, a := range e.Args {
					c.inText(a)
				}
			}
		}
	})
}

// inAnyOrder notes that the order of e's elements changes nothing, should it be keys(m) or values(m).
func (c *checker) inAnyOrder(e Expr) {
	for _, call := range []*CallExpr{keysCall(e), builtinCall(e, builtinValues)} {
		if call != nil {
			c.blind[call] = true
		}
	}
}

func (c *checker) loop(body Stmt) {
	c.fi.does |= doesLoop
	c.loops++
	c.stmt(body)
	c.loops--
}

func (c *checker) insert(s *InsertStmt) {
	t := c.lvalue(s.Coll)
	if s.Val == nil {
		if t.kind != kSet {
			panic(errAt(s.Coll.pos(), "+= (x) needs a set, not %s", t))
		}
		c.assign(t.elem, s.Key)
		return
	}
	switch t.kind {
	case kSeq:
		c.assign(tyInt, s.Key)
	case kMap:
		c.assign(t.key, s.Key)
	default:
		panic(errAt(s.Coll.pos(), "+= (k, v) needs a seq or map, not %s", t))
	}
	c.assign(t.elem, s.Val)
}

func (c *checker) foreach(s *ForeachStmt) {
	c.try(s.Coll, func() { c.over(s) })
	c.loop(s.Body)
}

// over checks what s goes through, and its invariants.
func (c *checker) over(s *ForeachStmt) {
	v := c.lvalue(s.Item)
	t := c.expr(s.Coll)
	elem := t.elem
	switch {
	case t.kind == kMap && c.verifier: // the verifier walks a map's keys
		elem = t.key
	case t.kind != kSeq && t.kind != kSet:
		panic(errAt(s.Coll.pos(), "foreach needs a seq or set, not %s", t))
	}
	if t.kind != kSeq {
		c.ordersMachines(s.Pos, t)
	}
	if !sameType(elem, v) {
		c.mismatch(s.Pos, v, elem)
	}
	_, shadowed := c.vars[loopVisited] // a local called visited stays one
	if t.kind != kSeq && !shadowed {
		c.vars[loopVisited] = &ty{kind: kSet, elem: elem}
	}
	c.states(s.Invariants)
	if !shadowed {
		delete(c.vars, loopVisited)
	}
}

// emit checks a sent, announced or raised event and its payload.
func (c *checker) emit(ev, payload Expr) {
	if lit, ok := ev.(*LitExpr); ok && lit.V == Null {
		panic(errAt(ev.pos(), "the null event can't be sent or raised"))
	}
	if t := c.expr(ev); !assignable(tyEvent, t) {
		c.mismatch(ev.pos(), t, tyEvent)
	}
	args := c.args(payload)
	if id, ok := ev.(*IdentExpr); ok {
		if name, ok := id.Const.(EventV); ok {
			c.payload(ev.pos(), c.evPayload(string(name)), args)
			return
		}
	}
	for _, a := range args { // an event value's payload type is unknown until run time
		c.expr(a)
	}
}

// args unpacks the parser's packed payload arguments.
func (c *checker) args(payload Expr) []Expr {
	if payload == nil {
		return nil
	}
	if t, ok := payload.(*TupleExpr); ok && t.Packed {
		return t.Elems
	}
	return []Expr{payload}
}

// payload is P's ValidatePayloadTypes: none for null, one that fits, or several matching a tuple's fields.
func (c *checker) payload(pos Pos, want *ty, args []Expr) {
	switch {
	case len(args) == 0:
		if !sameType(want, tyNull) {
			panic(errAt(pos, "missing payload of type %s", want))
		}
	case len(args) == 1:
		c.assign(want, args[0])
	case want.kind == kTuple:
		if len(want.elems) != len(args) {
			panic(errAt(pos, "payload takes %d arguments, got %d", len(want.elems), len(args)))
		}
		for i, a := range args {
			c.assign(want.elems[i], a)
		}
	default:
		panic(errAt(pos, "payload takes 1 argument, got %d", len(args)))
	}
}

func (c *checker) gotoStmt(s *GotoStmt) {
	if c.outerRet.kind != kNull {
		panic(errAt(s.Pos, "goto in a function that returns a value"))
	}
	c.prog.hide(c.prog.isBad(s.Target.Entry))
	args := c.args(s.Payload)
	want := 0
	if s.Target.Entry != nil {
		want = len(s.Target.Entry.Params)
	}
	if len(args) != want {
		panic(errAt(s.Pos, "state %s takes %d payload arguments, got %d", s.State, want, len(args)))
	}
	if want == 1 {
		c.assign(c.entryPayload(s.Target), s.Payload)
	}
	c.fi.does |= doesChangeState
}

func (c *checker) receive(s *ReceiveStmt) {
	c.fi.does |= doesReceive
	seen := map[string]bool{}
	for _, rc := range s.Cases {
		saved, savedRet := c.vars, c.ret
		c.vars = maps.Clone(c.vars)
		c.declare(rc.Fun)
		want := tyNull
		if len(rc.Fun.Params) > 0 {
			want = c.vars[rc.Fun.Params[0].Name]
		}
		for _, e := range rc.Events {
			if seen[e] {
				c.prog.note(errAt(s.Pos, "receive handles %s twice", e))
			}
			seen[e] = true
			c.try(rc.Fun, func() {
				got := c.evPayload(e)
				c.prog.hide(want == nil)
				if !assignable(want, got) {
					c.mismatch(s.Pos, got, want)
				}
			})
		}
		c.ret = tyNull
		c.loops++ // P doesn't check loop control inside receive cases
		c.stmt(rc.Fun.Body)
		c.loops--
		c.vars, c.ret = saved, savedRet
	}
}

// ---- expressions ----

// lvalue types an assignment target: P indexes seqs and maps there, not sets.
func (c *checker) lvalue(e Expr) *ty {
	return deeper(&c.depth, func() *ty { t := c.lvalueAt(e); c.prog.tys[e] = t; return t })
}

func (c *checker) lvalueAt(e Expr) *ty {
	switch e := e.(type) {
	case *FieldExpr:
		return c.field(e, c.lvalue(e.X))
	case *TupleIdxExpr:
		return c.tupleIdx(e, c.lvalue(e.X))
	case *IndexExpr:
		t := c.lvalue(e.X)
		switch t.kind {
		case kMap:
			c.assign(t.key, e.Idx)
		case kSeq:
			c.assign(tyInt, e.Idx)
		default:
			panic(errAt(e.Pos, "can't assign into an element of %s", t))
		}
		return t.elem
	case *IdentExpr:
		if e.Kind == MachineVar {
			c.fi.does |= doesAssign
		}
	}
	return c.expr(e)
}

func (c *checker) field(e *FieldExpr, t *ty) *ty {
	if c.proof > 0 {
		if ft := c.proofField(e, t); ft != nil {
			return ft
		}
	}
	if t.kind != kNamed {
		panic(errAt(e.Pos, "%s has no fields: .%s needs a named tuple", t, e.Name))
	}
	i := slices.Index(t.names, e.Name)
	if i < 0 {
		panic(errAt(e.Pos, "%s has no field %s", t, e.Name))
	}
	c.prog.hide(t.elems[i] == nil)
	return t.elems[i]
}

func (c *checker) tupleIdx(e *TupleIdxExpr, t *ty) *ty {
	if t.kind != kTuple {
		panic(errAt(e.Pos, ".%d needs an unnamed tuple, not %s", e.Idx, t))
	}
	if e.Idx >= len(t.elems) {
		panic(errAt(e.Pos, "%s has no field %d", t, e.Idx))
	}
	return t.elems[e.Idx]
}

func (c *checker) expr(e Expr) *ty {
	return deeper(&c.depth, func() *ty {
		c.prog.hide(c.prog.isBad(e))
		t := c.exprAt(e)
		c.prog.hide(t == nil)
		c.prog.tys[e] = t
		return t
	})
}

func (c *checker) exprAt(e Expr) *ty {
	switch e := e.(type) {
	case *LitExpr:
		return c.lit(e)
	case *IdentExpr:
		return c.ident(e)
	case *ThisExpr:
		if c.m == nil {
			panic(errAt(e.Pos, "this outside a machine"))
		}
		return c.machineRef(c.m)
	case *NondetExpr:
		if c.m != nil && c.m.Spec {
			panic(errAt(e.Pos, "a spec can't use $ or $$"))
		}
		c.fi.does |= doesNondet
		return tyBool
	case *TupleExpr:
		out := &ty{kind: kTuple, elems: make([]*ty, len(e.Elems))}
		if e.Names != nil {
			out.kind, out.names = kNamed, e.Names
			dupField(e.Names, e.Pos)
		}
		for i, x := range e.Elems {
			out.elems[i] = c.expr(x)
		}
		return out
	case *FieldExpr:
		return c.field(e, c.expr(e.X))
	case *TupleIdxExpr:
		return c.tupleIdx(e, c.expr(e.X))
	case *IndexExpr:
		t := c.expr(e.X)
		if t.kind == kSet {
			c.ordersMachines(e.Pos, t)
		}
		switch t.kind {
		case kSeq, kSet:
			c.assign(tyInt, e.Idx)
		case kMap:
			c.assign(t.key, e.Idx)
		default:
			panic(errAt(e.Pos, "can't index %s", t))
		}
		return t.elem
	case *UnaryExpr:
		t := c.expr(e.X)
		if e.Op == "!" && t.kind != kBool || e.Op == "-" && t.kind != kInt && t.kind != kFloat {
			panic(errAt(e.Pos, "operator %s doesn't apply to %s", e.Op, t))
		}
		return t
	case *BinaryExpr:
		return c.binary(e)
	case *CallExpr:
		return c.call(e)
	case *NewExpr:
		return c.newExpr(e)
	case *DefaultExpr:
		return c.typ(e.T)
	case *CastExpr:
		return c.cast(e)
	case *QuantExpr:
		c.proofOnly(e.Pos, "a quantifier")
		return c.quant(e)
	case *TestExpr:
		return c.test(e)
	case *TargetsExpr:
		c.proofOnly(e.Pos, "targets")
		c.event(e.X)
		if t := c.expr(e.Target); !assignable(tyMach, t) {
			c.mismatch(e.Target.pos(), t, tyMach)
		}
		return tyBool
	case *FlyingExpr:
		c.proofOnly(e.Pos, "sent and inflight")
		c.event(e.X)
		return tyBool
	case *StartedExpr:
		c.proofOnly(e.Pos, "started")
		t := c.expr(e.X)
		if !assignable(tyMach, t) {
			c.mismatch(e.X.pos(), t, tyMach)
		}
		for _, m := range c.kindsOf(t) {
			if !m.Spec && m.reentered {
				panic(errAt(e.Pos, "started can't tell whether a %s ran its start entry: a goto leads back into %s", m.Name, m.Start.Name))
			}
		}
		return tyBool
	case *WaitingExpr:
		c.proofOnly(e.Pos, "waiting")
		if t := c.expr(e.X); !assignable(tyMach, t) {
			c.mismatch(e.X.pos(), t, tyMach)
		}
		if e.Event != "" && c.prog.Events[e.Event] == nil {
			panic(errAt(e.EventAt, "unknown event %s", e.Event))
		}
		return tyBool
	case *BeforeExpr:
		c.proofOnly(e.Pos, "before")
		c.event(e.X)
		if t := c.expr(e.Y); t.kind == kEvent {
			e.Event = true
		} else if !assignable(tyMach, t) {
			c.mismatch(e.Y.pos(), t, tyMach)
		}
		return tyBool
	}
	panic(errAt(e.pos(), "unknown expression"))
}

func (c *checker) lit(e *LitExpr) *ty {
	switch v := e.V.(type) {
	case IntV:
		if v > math.MaxInt32 {
			panic(errAt(e.Pos, "%d is out of range for int", v))
		}
		return tyInt
	case BoolV:
		return tyBool
	case FloatV:
		return tyFloat
	case StrV:
		if n := formatArgs(string(v)); n != 0 {
			panic(errAt(e.Pos, "string needs %d format arguments, got 0", n))
		}
		return tyString
	}
	return tyNull
}

// formatArgs is P's PrintStmtNumArgs: how many arguments a format string uses, -1 when malformed.
func formatArgs(s string) int {
	n := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '{':
			i++
			if i >= len(s) {
				return -1
			}
			if s[i] == '{' {
				continue
			}
			j := strings.IndexByte(s[i:], '}')
			if j <= 0 {
				return -1
			}
			k, err := strconv.Atoi(s[i : i+j])
			if err != nil || k < 0 || strings.ContainsAny(s[i:i+j], "+-") {
				return -1
			}
			n = max(n, k+1)
			i += j
		case '}':
			i++
			if i >= len(s) || s[i] != '}' {
				return -1
			}
		}
	}
	return n
}

func (c *checker) ident(e *IdentExpr) *ty {
	c.prog.hide(e.Kind == Unresolved)
	switch e.Kind {
	case Local:
		t, ok := c.vars[e.Name]
		if c.prog.hide(ok && t == nil); t != nil {
			return t
		}
	case MachineVar:
		return c.mvars[c.m][e.Name]
	case GlobalParam:
		return c.typ(c.prog.Params[e.Name].Type)
	case Bound:
		if _, ok := c.vars[e.Name]; !ok && e.Name == loopVisited {
			panic(errAt(e.Pos, "visited: only a foreach over a set or map has it (a seq's progress is its index)"))
		}
		return c.vars[e.Name]
	case SpecRef:
		return tyMach
	case Constant:
		switch v := e.Const.(type) {
		case EnumV:
			return &ty{kind: kEnum, enum: v.Enum}
		case EventV:
			return tyEvent
		}
	default:
	}
	panic(errAt(e.Pos, "%s is not a declared variable", e.Name))
}

var arithOps = map[string]bool{"+": true, "-": true, "*": true, "/": true, "%": true}

func (c *checker) binary(e *BinaryExpr) *ty {
	if e.Op == "in" {
		c.inAnyOrder(e.Y)
	}
	l, r := c.expr(e.X), c.expr(e.Y)
	both := func(k tyKind) bool { return l.kind == k && r.kind == k }
	ok, beside := true, r // what l has to fit
	switch e.Op {
	case "+":
		ok = both(kString) || both(kInt) || both(kFloat)
	case "-", "*", "/", "<", ">", "<=", ">=":
		ok = both(kInt) || both(kFloat) || both(kString)
	case "%":
		ok = both(kInt) || both(kFloat)
	case "in":
		// in a proof, a machine may be looked up among a kind's: m: machine in a set[Car] (pogo's, not P's)
		member := func(t *ty) bool { return assignable(t, l) || c.proof > 0 && l.kind == kMachine && assignable(l, t) }
		switch r.kind {
		case kMap:
			c.expects(r.key, e.X)
			ok, beside = member(r.key), r.key
		case kSeq, kSet:
			c.expects(r.elem, e.X)
			ok, beside = member(r.elem), r.elem
		default:
			panic(errAt(e.Pos, "in needs a seq, set or map, not %s", r))
		}
	case "==", "!=":
		c.expects(l, e.Y)
		c.expects(r, e.X)
		ok = assignable(l, r) || assignable(r, l)
		c.lintNull(e, l, r)
	case "&&", "||", "==>", "<==>":
		ok = both(kBool)
	}
	if !ok {
		panic(errAt(e.Pos, "operator %s doesn't apply to %s and %s%s", e.Op, l, r, insteadOfNull(l, beside)))
	}
	if arithOps[e.Op] {
		return l
	}
	return tyBool
}

func (c *checker) call(e *CallExpr) *ty {
	if e.Old {
		return c.expr(e.Args[0])
	}
	c.prog.hide(e.Pure == nil && e.Fun == nil && !builtins[e.Name])
	if e.Pure != nil {
		for i, a := range e.Args {
			c.assign(c.typ(e.Pure.Params[i].Type), a)
		}
		return c.typ(e.Pure.Ret)
	}
	if e.Fun != nil {
		for i, a := range e.Args {
			c.assign(c.typ(e.Fun.Params[i].Type), a)
		}
		if c.f == nil {
			c.proofCalls = append(c.proofCalls, e)
		} else {
			c.funs[e.Fun].callers = append(c.funs[e.Fun].callers, c.f)
			if c.stated || len(c.quants) > 0 {
				c.innerCalls = append(c.innerCalls, e)
			}
		}
		if e.Fun.Ret == nil {
			return tyNull
		}
		return c.typ(e.Fun.Ret)
	}
	if e.Name == builtinFormat {
		var s StrV
		isStr := false
		if len(e.Args) > 0 {
			if lit, ok := e.Args[0].(*LitExpr); ok {
				s, isStr = lit.V.(StrV)
			}
		}
		if !isStr {
			panic(errAt(e.Pos, "format needs a string literal first"))
		}
		if n := formatArgs(string(s)); n != len(e.Args)-1 {
			panic(errAt(e.Pos, "format string needs %d arguments, got %d", n, len(e.Args)-1))
		}
		for _, a := range e.Args[1:] {
			if hasMachine(c.expr(a)) && !c.blind[e] { // its name
				c.prog.tellsApart = true
			}
		}
		return tyString
	}
	if e.Name == builtinChoose && len(e.Args) == 0 {
		c.fi.does |= doesNondet
		return tyBool
	}
	if e.Name == builtinChoose && len(e.Args) == 2 { // choose(values, fair)
		from, fair := c.expr(e.Args[0]), c.expr(e.Args[1])
		if (from.kind != kSeq && from.kind != kSet) || (fair.kind != kSeq && fair.kind != kSet) || !assignable(from.elem, fair.elem) {
			panic(errAt(e.Pos, "choose takes a seq or set of values, and of those a fair run takes: got %s and %s", from, fair))
		}
		c.fi.does |= doesNondet
		c.prog.choosesFairly = true
		return from.elem
	}
	if len(e.Args) != 1 {
		panic(errAt(e.Pos, "%s takes 1 argument, got %d", e.Name, len(e.Args)))
	}
	if e.Name == builtinSizeof || e.Name == builtinChoose {
		c.inAnyOrder(e.Args[0])
	}
	t := c.expr(e.Args[0])
	switch e.Name {
	case builtinSizeof:
		if t.kind == kSeq || t.kind == kSet || t.kind == kMap {
			return tyInt
		}
	case builtinKeys:
		if t.kind == kMap {
			if !c.blind[e] {
				c.ordersMachines(e.Pos, t.key)
			}
			return &ty{kind: kSeq, elem: t.key}
		}
	case builtinValues:
		if t.kind == kMap {
			if !c.blind[e] {
				c.ordersMachines(e.Pos, t.key)
			}
			return &ty{kind: kSeq, elem: t.elem}
		}
	case builtinChoose:
		c.fi.does |= doesNondet
		switch t.kind {
		case kSeq, kSet:
			return t.elem
		case kMap:
			return t.key
		case kInt:
			if lit, ok := e.Args[0].(*LitExpr); ok && lit.V.(IntV) > maxChoices {
				panic(errAt(e.Pos, "choose(%s): at most %d choices", lit.V, maxChoices))
			}
			return tyInt
		default:
		}
	}
	panic(errAt(e.Pos, "%s doesn't apply to %s", e.Name, t))
}

func (c *checker) newExpr(e *NewExpr) *ty {
	args := c.args(e.Payload)
	c.fi.does |= doesCreate
	perm, want := c.iface(e.Machine)
	c.prog.hide(perm == nil)
	c.payload(e.Pos, want, args)
	return perm
}

// cast is P's `as` (one type must fit the other) and `to` (numbers, enums to int, and machine references).
func (c *checker) cast(e *CastExpr) *ty {
	from, to := c.expr(e.X), c.typ(e.T)
	if !e.To {
		if !assignable(to, from) && !assignable(from, to) {
			panic(errAt(e.Pos, "can't cast %s as %s%s", from, to, insteadOfNull(from, to)))
		}
		return to
	}
	if to.kind != kPerm && to.kind != kInt && to.kind != kFloat {
		panic(errAt(e.Pos, "to converts only to int, float or a machine or interface, not %s", to))
	}
	ok := false
	switch from.kind {
	case kInt:
		ok = to.kind == kInt || to.kind == kFloat
	case kFloat:
		ok = to.kind == kFloat || to.kind == kInt
	case kEnum:
		ok = to.kind == kInt
	case kMachine:
		ok = to.kind == kPerm
	case kPerm:
		if to.kind == kPerm && !sameType(to, from) {
			if ev := missing(to.perms, from.perms); ev != "" {
				panic(errAt(e.Pos, "can't convert %s to %s: it may not receive %s", from, to, ev))
			}
		}
		ok = to.kind == kPerm
	default:
	}
	if !ok {
		panic(errAt(e.Pos, "can't convert %s to %s%s", from, to, insteadOfNull(from, to)))
	}
	return to
}

// ---- what functions may do, through their callees ----

// propagate spreads each function's effects to its callers, then applies P's restrictions on specs and on
// transition and exit handlers.
func (c *checker) propagate() {
	c.markRecursion()
	var stack []*FunDecl
	for _, f := range c.order {
		if c.funs[f].does != 0 {
			stack = append(stack, f)
		}
	}
	for len(stack) > 0 {
		f := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, caller := range c.funs[f].callers {
			if ci := c.funs[caller]; ci.does|c.funs[f].does != ci.does {
				ci.does |= c.funs[f].does
				stack = append(stack, caller)
			}
		}
	}
	for _, e := range c.proofCalls {
		if c.funs[e.Fun].does&doesOutside != 0 {
			c.prog.note(errAt(e.Pos, "a proof can't call %s: it sends, receives, creates machines, changes state or makes a nondeterministic choice", e.Name))
		}
	}
	for _, e := range slices.Concat(c.proofCalls, c.innerCalls) {
		if does := c.funs[e.Fun].does; does != 0 {
			c.prog.unprovable = unsupported(e.Pos, "a proof calling %s, which %s: write it as a pure function",
				e.Name, unprovable[does&-does])
			break
		}
	}
	for _, f := range c.order {
		fi := c.funs[f]
		if fi.owner != nil && fi.owner.Spec && fi.does&(doesNondet|doesCreate|doesSend|doesReceive) != 0 {
			c.prog.note(errAt(f.Pos, "spec %s can't create machines, send, receive or make nondeterministic choices", fi.owner.Name))
		}
		if fi.does&(doesChangeState|doesRaise) != 0 && fi.roles&(roleExit|roleTransition) != 0 {
			c.prog.note(errAt(f.Pos, "an exit or transition handler can't raise or change state"))
		}
	}
}

// markRecursion marks the functions that call themselves, through others too, or call one that does: what is left after taking
// away, again and again, those whose callees are all gone.
func (c *checker) markRecursion() {
	left := map[*FunDecl]int{} // calls to functions not taken away
	for _, f := range c.order {
		for _, g := range c.funs[f].callers {
			left[g]++
		}
	}
	gone := slices.DeleteFunc(slices.Clone(c.order), func(f *FunDecl) bool { return left[f] > 0 })
	for i := 0; i < len(gone); i++ {
		for _, g := range c.funs[gone[i]].callers {
			if left[g]--; left[g] == 0 {
				gone = append(gone, g)
			}
		}
	}
	for f, n := range left {
		if n > 0 {
			c.funs[f].does |= doesRecurse
		}
	}
}

// ---- the proof language ----

// proofs checks pure functions, invariants, axioms, init conditions and prove commands: each a bool over the
// global state, outside any machine.
func (c *checker) proofs() {
	pr := &c.prog.Proofs
	c.m, c.f, c.fi, c.vars = nil, nil, &funInfo{}, map[string]*ty{}
	c.proof++
	defer func() { c.proof-- }()
	for _, n := range slices.Sorted(maps.Keys(pr.Pures)) {
		d := pr.Pures[n]
		ret := c.known(d.Ret)
		if d.Body == nil {
			c.prog.tablesName = c.prog.tablesName || hasMachine(ret) || slices.ContainsFunc(d.Params, func(p Param) bool { return hasMachine(c.known(p.Type)) })
			continue
		}
		c.try(d.Body, func() {
			c.bind(d.Params, func() {
				t := c.expr(d.Body)
				c.prog.hide(ret == nil)
				if !assignable(ret, t) {
					c.mismatch(d.Body.pos(), t, ret)
				}
			})
		})
	}
	for _, inv := range pr.Invariants {
		if inv.Measure != nil {
			c.measure(inv)
		} else {
			c.cond(inv.Body)
		}
	}
	for _, e := range pr.Inits {
		c.cond(e)
	}
	for _, e := range pr.Axioms {
		c.try(e, func() {
			c.is(tyBool, e)
			inspectPure(e, func(e Expr) {
				if readsNow(e) {
					panic(errAt(e.pos(), "an axiom can't read what changes, such as a machine's state or variables: use an init-condition or an invariant"))
				}
			})
		})
	}
	for _, b := range pr.Blocks {
		for _, cmd := range b.Cmds {
			for _, inv := range slices.Concat(cmd.Goals, cmd.Premises) {
				if _, named := pr.InvByName[inv.Name]; !named {
					c.cond(inv.Body)
				}
			}
		}
	}
}

// bind runs f with params in scope as variables, restoring what they shadowed.
func (c *checker) bind(params []Param, f func()) {
	saved := c.vars
	c.vars = maps.Clone(saved)
	for _, p := range params {
		c.vars[p.Name] = c.known(p.Type)
	}
	f()
	c.vars = saved
}

func (c *checker) quant(e *QuantExpr) *ty {
	if e.New && (len(e.Bound) != 1 || c.typ(e.Bound[0].Type).kind != kEvent) {
		panic(errAt(e.Pos, "forall new and exists new take one event variable"))
	}
	c.quants = append(c.quants, e)
	c.bind(e.Bound, func() { c.is(tyBool, e.Body) })
	c.quants = c.quants[:len(c.quants)-1]
	return tyBool
}

// lintNull warns of `x != default(T)` (or ==) for x bound to machine kind T: the quantifier skips null, so it is
// decided. l and r are the operands' types.
func (c *checker) lintNull(e *BinaryExpr, l, r *ty) {
	id, ok := e.X.(*IdentExpr)
	_, dflt := e.Y.(*DefaultExpr)
	t := l
	if !ok || !dflt {
		id, ok = e.Y.(*IdentExpr)
		_, dflt = e.X.(*DefaultExpr)
		t = r
	}
	if !ok || !dflt || id.Kind != Bound || t.kind != kPerm || c.prog.MachineByID[t.name] == nil {
		return
	}
	set := "" // the set id is drawn from, `id in s` in its quantifier's body
	for _, q := range slices.Backward(c.quants) {
		if !slices.ContainsFunc(q.Bound, func(p Param) bool { return p.Name == id.Name }) {
			continue
		}
		inspect(q.Body, func(x Expr) {
			if b, ok := x.(*BinaryExpr); ok && b.Op == "in" && set == "" {
				if v, ok := b.X.(*IdentExpr); ok && v.Name == id.Name {
					set = written(b.Y)
				}
			}
		})
		break
	}
	always, hint := "always true", fmt.Sprintf("write !(default(%s) in %s)", t, set)
	if e.Op == "==" {
		always = "always false"
	}
	if set == "" {
		hint = fmt.Sprintf("drop it; to keep null out of a set s, write !(default(%s) in s)", t)
	}
	c.prog.Warnings = append(c.prog.Warnings, Warning{Pos: e.Pos, Msg: always + ": quantifiers skip null", Hint: hint})
}

// written is x as written, for the simple forms a hint names (a variable, its fields, a call without arguments), or "".
func written(x Expr) string {
	switch x := x.(type) {
	case *IdentExpr:
		return x.Name
	case *ThisExpr:
		return "this"
	case *FieldExpr:
		if s := written(x.X); s != "" {
			return s + "." + x.Name
		}
	case *CallExpr:
		if len(x.Args) == 0 {
			return x.Name + "()"
		}
	}
	return ""
}

// event checks that e is an event label.
func (c *checker) event(e Expr) {
	if t := c.expr(e); t.kind != kEvent {
		panic(errAt(e.pos(), "%s is not an event", t))
	}
}

// kindsOf are the machines a value of type t may be: its machine kind, or every machine and spec.
func (c *checker) kindsOf(t *ty) []*MachineDecl {
	if m := c.prog.MachineByID[t.name]; t.kind == kPerm && m != nil {
		return []*MachineDecl{m}
	}
	return c.prog.Machines
}

// test resolves `x is K`: a machine kind, an event kind, or a state of x's machine.
func (c *checker) test(e *TestExpr) *ty {
	t := c.expr(e.X)
	switch m := c.prog.MachineByID[e.Name]; {
	case m != nil:
		if !assignable(tyMach, t) {
			c.mismatch(e.X.pos(), t, tyMach)
		}
		e.Machine = m
	case c.prog.Events[e.Name] != nil:
		if t.kind != kEvent {
			c.mismatch(e.X.pos(), t, tyEvent)
		}
		e.Event = e.Name
		c.proofOnly(e.Pos, "is on an event")
	default:
		c.proofOnly(e.Pos, "is on a state")
		if !assignable(tyMach, t) {
			panic(errAt(e.NameAt, "unknown machine, event or state %s", e.Name))
		}
		owners := c.kindsOf(t)
		if id, ok := e.X.(*IdentExpr); ok && id.Kind == SpecRef {
			owners = []*MachineDecl{c.prog.MachineByID[id.Name]}
		}
		for _, m := range owners {
			if s := m.StateByName[e.Name]; s != nil {
				if e.State != nil {
					panic(errAt(e.Pos, "state %s is in both %s and %s: test a variable of machine type", e.Name, e.StateOf.Name, m.Name))
				}
				e.State, e.StateOf = s, m
			}
		}
		if e.State == nil {
			panic(errAt(e.NameAt, "unknown machine, event or state %s", e.Name))
		}
	}
	return tyBool
}

// proofField types x.f where x is a machine (its variable f), a spec (Spec.f) or an event label (its payload's
// field f); nil when x is none of those.
func (c *checker) proofField(e *FieldExpr, t *ty) *ty {
	field := func(m *MachineDecl) *ty {
		ft, ok := c.mvars[m][e.Name]
		if !ok {
			panic(errAt(e.Pos, "%s has no variable %s", m.Name, e.Name))
		}
		e.Slot = slices.Index(m.fields, e.Name)
		c.prog.hide(ft == nil)
		return ft
	}
	if id, ok := e.X.(*IdentExpr); ok && id.Kind == SpecRef {
		e.Spec = c.prog.MachineByID[id.Name]
		return field(e.Spec)
	}
	switch t.kind {
	case kPerm:
		if m := c.prog.MachineByID[t.name]; m != nil {
			e.Machine = m
			return field(m)
		}
	case kEvent:
		if t.name == "" {
			return nil
		}
		p := c.evPayload(t.name)
		if i := slices.Index(p.names, e.Name); p.kind == kNamed && i >= 0 {
			e.Event = t.name
			return p.elems[i]
		}
		panic(errAt(e.Pos, "%s's payload has no field %s", t.name, e.Name))
	default:
	}
	return nil
}
