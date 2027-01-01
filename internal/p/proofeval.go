package p

import (
	"fmt"
	"slices"
)

// Proof expressions in a replay, evaluated over its finite world: its machines and specs, and the labels sent so far.
// What can't be evaluated there (a quantifier over ints, over unsent labels) stops with proofOnly.

const opImplies, opIff = "==>", "<==>"

// labelV is an event label in a replay: its message, and whether it was sent and is in flight.
type labelV struct {
	msg          message
	sent, flying bool
}

func (labelV) value() {}
func (l labelV) String() string {
	return fmt.Sprintf("%s to #%d (label %d)", evString(l.msg.ev), l.msg.to, l.msg.n)
}

// label is msg as a label, sent and in flight as the replay has it.
func (rp *replaying) label(msg message) labelV {
	return labelV{msg, slices.ContainsFunc(rp.sent, msg.is), slices.ContainsFunc(rp.flying, msg.is)}
}

// proof compiles proof expression e, which only a replay can evaluate, and not everywhere.
func (c *compiler) proof(e Expr) valueOf {
	x := c.proof1(e)
	return func(m *machine, fr *frame) Value {
		if m.r.replay == nil {
			m.fail(e.pos(), "can't evaluate this expression: proof expressions only run in pogo verify")
		}
		if x != nil {
			if v := x(m, fr); v != nil {
				return v
			}
		}
		panic(proofOnly(fmt.Sprintf("%s: the interpreter can't evaluate this proof expression", e.pos())))
	}
}

// proof1 is proof's: nil, or giving nil, where a replay can't evaluate e.
func (c *compiler) proof1(e Expr) valueOf {
	switch e := e.(type) {
	case *FieldExpr:
		return c.proofField(e)
	case *QuantExpr:
		if e.New {
			return nil
		}
		body := c.cond(e.Body)
		return truth(func(m *machine, fr *frame) bool { return m.quant(fr, e, body, 0) })
	case *TestExpr:
		if e.State != nil && e.StateOf.Spec { // its name has no value
			return func(m *machine, _ *frame) Value { return BoolV(m.r.monitorOf(e.StateOf).state == e.State) }
		}
		x := c.expr(e.X)
		if e.Event != "" {
			return func(m *machine, fr *frame) Value {
				l, ok := x(m, fr).(labelV)
				return BoolV(ok && l.msg.ev.name == e.Event)
			}
		}
		return func(m *machine, fr *frame) Value {
			mv, ok := x(m, fr).(MachineV)
			return BoolV(ok && mv.Name == e.StateOf.Name && m.r.machines[mv.ID-1].state == e.State)
		}
	case *TakeableExpr:
		x := c.expr(e.X)
		return func(m *machine, fr *frame) Value {
			l, ok := x(m, fr).(labelV)
			return BoolV(ok && l.flying && e.takes(m.r.machines[l.msg.to-1], l.msg.ev.name))
		}
	case *TargetsExpr:
		x, target := c.expr(e.X), c.expr(e.Target)
		return func(m *machine, fr *frame) Value {
			l, ok := x(m, fr).(labelV)
			t, isM := target(m, fr).(MachineV)
			return BoolV(ok && isM && l.msg.to == t.ID)
		}
	case *FlyingExpr:
		x := c.expr(e.X)
		return func(m *machine, fr *frame) Value {
			l, ok := x(m, fr).(labelV)
			return BoolV(ok && (e.Sent && l.sent || !e.Sent && l.flying))
		}
	case *StartedExpr:
		x := c.expr(e.X)
		return func(m *machine, fr *frame) Value {
			mv, ok := x(m, fr).(MachineV)
			g, pending := m.r.replay.pending[mv.ID]
			return BoolV(!ok || !pending || mv.ID > len(m.r.machines) || g.s != m.r.machines[mv.ID-1].decl.Start)
		}
	case *WaitingExpr:
		x := c.expr(e.X)
		kind := c.prog.MachineByID[c.prog.tyIn(c.code, e.X).name] // nil: any
		return func(m *machine, fr *frame) Value {
			mv, ok := x(m, fr).(MachineV)
			if !ok || mv.ID > len(m.r.machines) || kind != nil && mv.Name != kind.Name || m.r.machines[mv.ID-1].park != receiving {
				return BoolV(false)
			}
			fs := m.r.machines[mv.ID-1].frames
			return BoolV(e.Event == "" || fs[len(fs)-1].waitsFor(e.Event))
		}
	case *BeforeExpr:
		x, y := c.expr(e.X), c.expr(e.Y)
		return func(m *machine, fr *frame) Value {
			rp := m.r.replay
			if rp.causes == nil {
				return nil
			}
			a, ok := x(m, fr).(labelV)
			if !ok || !a.flying {
				return BoolV(false)
			}
			var sent []int64
			switch y := y(m, fr).(type) {
			case labelV:
				if i := slices.IndexFunc(rp.flying, y.msg.is); i >= 0 {
					sent = rp.causes.before[i]
				}
			case MachineV:
				if y.ID <= len(rp.causes.known) {
					sent = rp.causes.known[y.ID-1]
				}
			}
			return BoolV(slices.Contains(sent, a.msg.n))
		}
	}
	return nil
}

// proofField reads a machine's or spec's variable, or a label's payload field; it gives nil where it can't.
func (c *compiler) proofField(e *FieldExpr) valueOf {
	if e.Spec != nil {
		return func(m *machine, _ *frame) Value { return m.r.replay.reads(m.r.monitorOf(e.Spec), e.Slot) }
	}
	x := c.expr(e.X)
	if e.Machine != nil {
		return func(m *machine, fr *frame) Value {
			if mv, ok := x(m, fr).(MachineV); ok && m.r.machines[mv.ID-1].decl == e.Machine {
				return m.r.replay.reads(m.r.machines[mv.ID-1], e.Slot)
			}
			return nil
		}
	}
	return func(m *machine, fr *frame) Value {
		if l, ok := x(m, fr).(labelV); ok && l.msg.ev.name == e.Event {
			if t, ok := l.msg.ev.payload.(*TupleV); ok {
				if i := slices.Index(t.Names, e.Name); i >= 0 {
					return t.Elems[i]
				}
			}
		}
		return nil
	}
}

// value evaluates e, an expression outside any handler.
func (m *machine) value(e Expr) Value { return m.r.formula(e)(m, nil) }

// holds is value for a condition.
func (m *machine) holds(e Expr) bool {
	b, ok := m.value(e).(BoolV)
	if !ok {
		m.fail(e.pos(), "condition is not a bool")
	}
	return bool(b)
}

// formula is e compiled, once.
func (r *run) formula(e Expr) valueOf {
	x := r.formulas[e]
	if x == nil {
		if r.formulas == nil {
			r.formulas = map[Expr]valueOf{}
		}
		x = r.prog.formula(e)
		r.formulas[e] = x
	}
	return x
}

// quant evaluates e, whose body is body, from its i-th bound variable on, each taking every value of its domain.
func (m *machine) quant(fr *frame, e *QuantExpr, body holds, i int) bool {
	if i == len(e.Bound) {
		return body(m, fr)
	}
	b := e.Bound[i]
	for _, v := range m.domain(fr, e, b) {
		was := m.r.bind(b.Name, v)
		holds := m.quant(fr, e, body, i+1)
		m.r.unbind(was)
		if holds == e.Exists {
			return e.Exists
		}
	}
	if t := m.r.replay.ty(b.Type); t.kind == kEvent && t.name == "" && gotoDecides(e, b.Name) {
		panic(proofOnly(fmt.Sprintf("%s: %s may be a goto on its way, as in P, and the interpreter can't range over those; name its events "+
			"(%s is ...) if you don't mean them", e.Pos, b.Name, b.Name)))
	}
	return !e.Exists
}

// prior is a bound variable's value before bind, for unbind to put back.
type prior struct {
	name string
	v    Value
	had  bool
}

// bind sets bound variable name to v, returning what it was; no closure to restore it, as bind runs per evaluation.
func (r *run) bind(name string, v Value) prior {
	if r.bound == nil {
		r.bound = map[string]Value{}
	}
	old, had := r.bound[name]
	r.bound[name] = v
	return prior{name, old, had}
}

func (r *run) unbind(was prior) {
	if was.had {
		r.bound[was.name] = was.v
	} else {
		delete(r.bound, was.name)
	}
}

// unbindAll undoes binds, last first.
func (r *run) unbindAll(was []prior) {
	for i := len(was) - 1; i >= 0; i-- {
		r.unbind(was[i])
	}
}

// valued is d's body, compiled.
func (d *PureDecl) valued(prog *Program) valueOf {
	d.compile.Do(func() { d.value = prog.formula(d.Body) })
	return d.value
}

// pureCall evaluates pure function d, which has a body, at args.
func (m *machine) pureCall(d *PureDecl, args []Value) Value {
	var buf [4]prior
	was := buf[:0]
	for i, p := range d.Params {
		was = append(was, m.r.bind(p.Name, args[i]))
	}
	m.depth++
	defer func() {
		m.depth--
		m.r.unbindAll(was)
	}()
	body := d.valued(m.r.prog)
	if m.depth%hopEvery == 0 { // it may call itself
		return onNewStack(func() Value { return body(m, nil) })
	}
	return body(m, nil)
}

// domain is every value b can take in the replay's world: machines and null, sets of them, bools, enums, and the
// labels sent when the body only looks at sent ones. Ints come from a guard, or else the world's limit.
func (m *machine) domain(fr *frame, e *QuantExpr, b Param) []Value {
	t, ms := m.r.replay.ty(b.Type), m.r.machines[m.r.base:]
	kind := t.kind == kPerm && m.r.prog.MachineByID[t.name] != nil
	all := make([]Value, 0, len(ms)+1)
	for _, o := range ms {
		if !kind || o.self.(MachineV).Name == t.name {
			all = append(all, o.self)
		}
	}
	if !kind && m.r.replay.s != nil { // a check's worlds give pure functions no value at null
		all = append(all, Null)
	}
	switch {
	case kind:
		return all
	case t.kind == kPerm || t.kind == kMachine:
		return all
	case t.kind == kSet && (t.elem.kind == kPerm || t.elem.kind == kMachine):
		var out []Value
		for bits := range 1 << len(all) {
			s := &SetV{}
			for j, v := range all {
				if bits&(1<<j) != 0 {
					s.Add(v)
				}
			}
			out = append(out, s)
		}
		return out
	case t.kind == kBool:
		return []Value{BoolV(false), BoolV(true)}
	case t.kind == kEnum:
		var out []Value
		for i := range t.enum.Elems {
			out = append(out, EnumV{t.enum, i})
		}
		return out
	case t.kind == kEvent && onlySent(e, b.Name):
		var out []Value
		for _, msg := range m.r.replay.sent {
			if t.name == "" || msg.ev.name == t.name {
				out = append(out, m.r.replay.label(msg))
			}
		}
		return out
	}
	if vs, ok := m.guarded(fr, e, b); ok {
		return vs
	}
	if t.kind == kInt {
		if vs := m.r.replay.limit.values(e); vs != nil {
			return vs
		}
	}
	panic(proofOnly(fmt.Sprintf("%s: the interpreter can't range %s over every %s", e.Pos, b.Name, m.r.replay.ty(b.Type))))
}

// flipped is the comparison y op' x for x op y.
var flipped = map[string]string{"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "=="}

// maxGuarded bounds a domain read off a guard.
const maxGuarded = 1 << 16

// binding is a bound variable's value.
type binding struct {
	name string
	v    Value
}

// guarded is b's domain read off e's body: every b outside it leaves the body as it is at one b inside, so the
// quantifier needs only those. An exists needs its guard to hold: guardDomain's. A forall's body is false only where
// a guard holds: a negation's operand, an implication's premise (or, on, its conclusion's), a side of a disjunction,
// each conjunct's, a side of an == of bools; one more value, any, covers what doesn't read b.
func (m *machine) guarded(fr *frame, e *QuantExpr, b Param) (vs []Value, ok bool) {
	body := e.Body
	for q, isQ := body.(*QuantExpr); isQ && q.Exists == e.Exists && !q.New; q, isQ = body.(*QuantExpr) {
		body = q.Body
	}
	if e.Exists {
		return m.guardDomain(fr, body, b.Name, nil)
	}
	rp := m.r.replay
	where := func(guard, g Expr) ([]Value, bool) { return m.guardDomain(fr, rp.and(guard, g), b.Name, nil) }
	// a domain outside which x holds, where guard (nil: true) does, or, unless all, is false at any b if at one
	var each func(x, guard Expr, all bool) ([]Value, bool)
	each = func(x, guard Expr, all bool) ([]Value, bool) {
		if !rp.mentions(x, b.Name) {
			return nil, !all
		}
		switch x := x.(type) {
		case *UnaryExpr:
			if x.Op == "!" {
				return where(guard, x.X)
			}
		case *BinaryExpr:
			switch x.Op {
			case opImplies:
				if vs, ok := where(guard, x.X); ok {
					return vs, true
				}
				return each(x.Y, rp.and(guard, x.X), all || rp.mentions(x.X, b.Name))
			case "||":
				if vs, ok := each(x.X, guard, all || rp.mentions(x.Y, b.Name)); ok {
					return vs, true
				}
				return each(x.Y, guard, all || rp.mentions(x.X, b.Name))
			case "&&":
				l, lok := each(x.X, guard, all)
				r, rok := each(x.Y, guard, all)
				return append(l, r...), lok && rok
			case "==": // of bools: false only where a side holds
				if t := m.r.prog.tys[x.X]; t == nil || t.kind != kBool {
					return nil, false
				}
				l, lok := where(guard, x.X)
				r, rok := where(guard, x.Y)
				return append(l, r...), lok && rok
			}
		}
		return nil, false
	}
	vs, ok = each(body, nil, false)
	return append(vs, Default(b.Type)), ok && len(vs) < maxGuarded
}

// and is guard && g (g when guard is nil), the same node each time: guarded builds them per evaluation.
func (rp *replaying) and(guard, g Expr) Expr {
	if guard == nil {
		return g
	}
	k := [2]Expr{guard, g}
	if a, ok := rp.ands[k]; ok {
		return a
	}
	if rp.ands == nil {
		rp.ands = map[[2]Expr]Expr{}
	}
	a := &BinaryExpr{Op: "&&", X: guard, Y: g}
	rp.ands[k] = a
	return a
}

// mentions is mentions, remembered: guarded asks it of the same subexpressions per evaluation.
func (rp *replaying) mentions(e Expr, name string) bool {
	k := mention{e, name}
	if m, ok := rp.mentioned[k]; ok {
		return m
	}
	if rp.mentioned == nil {
		rp.mentioned = map[mention]bool{}
	}
	m := mentions(e, name)
	rp.mentioned[k] = m
	return m
}

type mention struct {
	e    Expr
	name string
}

// mentions is whether e reads the bound variable name.
func mentions(e Expr, name string) bool {
	found := false
	inspect(e, func(x Expr) { found = found || isBound(x, name) })
	return found
}

// isBound is whether x is the bound variable name.
func isBound(x Expr, name string) bool {
	id, isID := x.(*IdentExpr)
	return isID && id.Name == name && id.Kind == Bound
}

// guardDomain is guarded's domain for the bound variable name, where guard is true, binds the values of other variables.
func (m *machine) guardDomain(fr *frame, guard Expr, name string, binds []binding) (vs []Value, ok bool) {
	// a bound tried on variables not bound yet stops with proofOnly: no domain from it
	eval := func(x Expr, binds []binding) (v Value, ok bool) {
		defer func() {
			if rec := recover(); rec != nil {
				if _, po := rec.(proofOnly); !po {
					panic(rec)
				}
				ok = false
			}
		}()
		was := make([]prior, 0, 8)
		for _, bd := range binds {
			was = append(was, m.r.bind(bd.name, bd.v))
		}
		defer m.r.unbindAll(was)
		return m.r.formula(x)(m, fr), true
	}
	// conjuncts, looking into pure calls given b: there b is the parameter, and the others their arguments' values
	type conjunct struct {
		x     Expr
		name  string
		binds []binding
	}
	var conj []conjunct
	var split func(x Expr, name string, binds []binding)
	split = func(x Expr, name string, binds []binding) {
		if bin, isBin := x.(*BinaryExpr); isBin && bin.Op == "&&" {
			split(bin.X, name, binds)
			split(bin.Y, name, binds)
			return
		}
		if c, isCall := x.(*CallExpr); isCall && c.Pure != nil && c.Pure.Body != nil {
			at, inner := -1, slices.Clone(binds)
			for j, a := range c.Args {
				if isBound(a, name) {
					at = j
				} else if v, ok := eval(a, binds); ok {
					inner = append(inner, binding{c.Pure.Params[j].Name, v})
				}
			}
			if at >= 0 {
				split(c.Pure.Body, c.Pure.Params[at].Name, inner)
				return
			}
		}
		conj = append(conj, conjunct{x, name, binds})
	}
	split(guard, name, binds)
	var lo, hi *IntV
	for _, cj := range conj {
		is := func(x Expr) bool { return isBound(x, cj.name) }
		bin, isBin := cj.x.(*BinaryExpr)
		if !isBin {
			continue
		}
		if bin.Op == "||" {
			l, lok := m.guardDomain(fr, bin.X, cj.name, cj.binds)
			r, rok := m.guardDomain(fr, bin.Y, cj.name, cj.binds)
			if lok && rok && len(l)+len(r) <= maxGuarded {
				return append(l, r...), true
			}
			continue
		}
		if bin.Op == "in" && is(bin.X) {
			if v, ok := eval(bin.Y, cj.binds); ok {
				if elems, ok := elemsOf(v); ok {
					if mv, isMap := v.(*MapV); isMap {
						elems = mv.Keys()
					}
					return elems, true
				}
			}
			continue
		}
		x, op := bin.X, bin.Op
		off, bounds := shifted(bin.Y, cj.name) // x op b + off
		if c, left := shifted(x, cj.name); left {
			x, op, off, bounds = bin.Y, flipped[op], c, true
		}
		if !bounds || is(x) {
			continue
		}
		v, ok := eval(x, cj.binds)
		n, isInt := v.(IntV)
		if isInt && off != 0 {
			if n-off > n != (off < 0) { // past an int64
				continue
			}
			n -= off
			v = n
		}
		if ok && op == "==" {
			return []Value{v}, true
		}
		if !ok || !isInt {
			continue
		}
		switch op {
		case "<=":
			lo = &n
		case "<":
			n++
			lo = &n
		case ">":
			hi = &n
		case ">=":
			n++
			hi = &n
		}
	}
	if lo == nil || hi == nil || *hi-*lo > maxGuarded {
		return nil, false
	}
	for i := *lo; i < *hi; i++ {
		vs = append(vs, i)
	}
	return vs, true
}

// shifted is c where x is the bound variable name plus c: name itself, or a literal added to it or taken from it.
func shifted(x Expr, name string) (c IntV, ok bool) {
	if isBound(x, name) {
		return 0, true
	}
	bin, isBin := x.(*BinaryExpr)
	if !isBin || bin.Op != "+" && bin.Op != "-" {
		return 0, false
	}
	by, lit := bin.X, bin.Y
	if bin.Op == "+" && isBound(lit, name) {
		by, lit = lit, by
	}
	n, isInt := litIntExpr(lit)
	if bin.Op == "-" {
		n = -n
	}
	return IntV(n), isInt && isBound(by, name)
}

// onlySent is whether e's body holds for every unsent label bound to name (forall: `sent name ==> ...`), or fails
// for each (exists: `sent name && ...`), so that ranging over the sent ones decides it.
func onlySent(e *QuantExpr, name string) bool {
	body := e.Body
	for {
		q, ok := body.(*QuantExpr)
		if !ok || q.Exists != e.Exists {
			break
		}
		body = q.Body
	}
	op := opImplies
	if e.Exists {
		op = "&&"
	}
	bin, ok := body.(*BinaryExpr)
	if !ok || bin.Op != op {
		return false
	}
	var guarded func(x Expr) bool
	guarded = func(x Expr) bool {
		switch x := x.(type) {
		case *BinaryExpr:
			return x.Op == "&&" && (guarded(x.X) || guarded(x.Y))
		case *FlyingExpr:
			id, ok := x.X.(*IdentExpr)
			return ok && id.Name == name
		case *BeforeExpr:
			return isBound(x.X, name) || isBound(x.Y, name)
		}
		return false
	}
	if e.Exists {
		return guarded(body)
	}
	return guarded(bin.X)
}

// gotoDecides is whether a goto on its way as e's event variable name, where domain has only the sent ones, could settle e.
func gotoDecides(e *QuantExpr, name string) bool {
	harmless := 1 // the body of a forall is true for it, an exists' false
	if e.Exists {
		harmless = -1
	}
	return ofGoto(e.Body, name) != harmless && onlySent(e, name)
}

// ofGoto is x, true (1) or false (-1), when event variable name is a goto, which in P's proofs is an event of no kind; 0 if it depends
// on more.
func ofGoto(x Expr, name string) int {
	switch x := x.(type) {
	case *TestExpr:
		if isBound(x.X, name) && x.Event != "" {
			return -1
		}
	case *BeforeExpr:
		if isBound(x.X, name) || isBound(x.Y, name) {
			return -1
		}
	case *UnaryExpr:
		if x.Op == "!" {
			return -ofGoto(x.X, name)
		}
	case *QuantExpr:
		if slices.ContainsFunc(x.Bound, func(b Param) bool { return b.Name == name }) {
			return 0
		}
		if x.Exists { // true only if there is something to range over
			return min(ofGoto(x.Body, name), 0)
		}
		return max(ofGoto(x.Body, name), 0)
	case *BinaryExpr:
		switch x.Op {
		case "&&":
			return min(ofGoto(x.X, name), ofGoto(x.Y, name))
		case "||":
			return max(ofGoto(x.X, name), ofGoto(x.Y, name))
		case opImplies:
			return max(-ofGoto(x.X, name), ofGoto(x.Y, name))
		}
	}
	return 0
}

// monitorOf is spec d's monitor.
func (r *run) monitorOf(d *MachineDecl) *machine {
	i := slices.IndexFunc(r.monitors, func(m *machine) bool { return m.decl == d })
	return r.monitors[i]
}

// peel splits an invariant forall (x...) :: P ==> forall (y...) :: Q into the variables bound on the way (each with
// its quantifier), the premises (P) and the core (Q): it fails where, for some values of them, the premises hold and
// the core doesn't.
func peel(body Expr) (bound []Param, quants []*QuantExpr, premises []Expr, core Expr) {
	for {
		if q, ok := body.(*QuantExpr); ok && !q.Exists && !q.New {
			for _, b := range q.Bound {
				bound, quants = append(bound, b), append(quants, q)
			}
			body = q.Body
			continue
		}
		if b, ok := body.(*BinaryExpr); ok && b.Op == opImplies && len(bound) > 0 {
			if q, ok := b.Y.(*QuantExpr); ok && !q.Exists && !q.New {
				premises, body = append(premises, b.X), q
				continue
			}
		}
		return bound, quants, premises, body
	}
}
