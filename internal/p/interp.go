package p

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
)

type event struct {
	name    string
	payload Value
}

const (
	haltEvent = "halt" // stops the machine that takes it, unless its state handles it
	nullEvent = "null" // a state's `on null`: taken when no queued event can be
)

// park is where a machine waits for the scheduler.
type park int

const (
	unstarted park = iota // its start entry is yet to run
	preempted             // mid-handler, at a send or new
	turning               // mid-handler, on its way into a state: see merge
	idle                  // between events
	receiving             // blocked in receive
	dead                  // halted, failed, or the run is over
)

// situation is what a machine's steps change, and a saved state keeps.
type situation struct {
	park      park
	state     *StateDecl
	vars      []Value // by slot, as decl.fields
	inbox     []event
	satisfied bool     // a scenario that reached a cold state this run
	passed    int32    // how many events at the inbox's front it leaves there where it waits, as far as next has looked
	frames    []*frame // the calls under way, the innermost last
	move      crossing // the way to another state they are a part of
	out       outgoing // what it is about to send, announce or create
	goes      uint64   // paused in a merge into a loop of gotos: what fixes the rest of its step; else 0
	hashes
}

// machine is one running machine or spec monitor. One runs at a time, the one the scheduler picked, so a run replays
// exactly; a monitor runs in the step of whoever sent or announced.
type machine struct {
	situation
	r       *run
	id      int
	decl    *MachineDecl
	self    Value  // MachineV of this machine, built once
	bit     uint64 // a monitor's, in acts.tells
	payload Value  // the start state's entry payload

	ranked  bool    // PCT or POS has given it a priority
	ready   int     // PCT and POS: 1 + the last step it was enabled at
	can     reach   // enabled's last answer; 0: it changed since
	turn    reach   // for localFirst: can, as far as is known
	place   uint64  // and where m is in its code, with its values and events, for habits
	at      int     // idle: 1 + the event it would take, as enabled found; later ones don't change it; 0: not known
	depth   int     // pure functions under way, for hopping as deeper does
	scratch []Value // builtins' arguments, a stack: nested calls push above their caller's
	foreign Call    // what foreign functions get, made once
	stopped bool    // it stopped in them

	// exhaustive search
	saved    *situation // it as it is now; nil: changed since it was last saved
	lent     bool       // its variables and frames are a saved state's too
	due      bool       // the pause after its last send or new is still to come
	branched bool       // its step made a choice
}

// hashes are what the exhaustive search last found of a machine, until it changes.
type hashes struct {
	hash    uint64 // its part of the fingerprint
	names   uint64 // the machines it knows by name, by bitOf
	blind   uint64 // for canonical: its hash blind to machine ids
	tells   []tell // and what it says of machines
	byNames bool   // the order in one of its values depends on how machines are named
	hashed  bool   // hash is known
	listed  bool   // names is
	looked  bool   // the rest is
}

func (m *machine) String() string {
	if m.decl.Spec {
		return m.decl.Name
	}
	return fmt.Sprintf("%s(%d)", m.decl.Name, m.id)
}

type bugError struct {
	msg      string
	pos      Pos    // where the program failed, when it did (not for liveness or a schedule's end)
	what     string // the verifier's obligation the failure breaks, if any: a trace of it settles that goal
	internal bool   // pogo failed, not the program
	unbegun  bool   // see Bug.Unbegun
	assumed  bool   // an assume doesn't hold: to verify, no such run is in the model
}

// The texts of the verifier's obligations a run can break, shared so a failure names the one it breaks.
const (
	whatAssertion = "assertion"
	whatDivisor   = "the divisor isn't zero"
	whatIndex     = "the index is in range"
	whatInsertAt  = "the insert index is in range"
	whatKey       = "the map has the key"
	whatNewKey    = "the map doesn't have the key yet"
	whatEvent     = "the event isn't null"
	whatTarget    = "the target isn't null"
)

var whatChoose = fmt.Sprintf("choose has 1..%d values to pick from", maxChoices)

func whatCast(to *ty) string { return "the cast to " + to.String() + " holds" }

func whatRaised(m, ev, s string) string { return fmt.Sprintf("%s handles raised %s in %s", m, ev, s) }

func whatRaisedDeferred(ev, s string) string {
	return fmt.Sprintf("raised %s isn't deferred in %s", ev, s)
}

func (m *machine) fail(pos Pos, format string, args ...any) { m.breaks(pos, "", format, args...) }

// breaks fails the run at pos, breaking the verifier's obligation what.
func (m *machine) breaks(pos Pos, what, format string, args ...any) {
	panic(&bugError{msg: fmt.Sprintf("%s: %s", pos, fmt.Sprintf(format, args...)), pos: pos, what: what})
}

// outOfTime ends a run whose context did, which execute reports.
type outOfTime struct{}

// failure turns what ended a machine (or a monitor's start) into the run's bug; nil for none.
func failure(who *machine, rec any) *bugError {
	switch e := rec.(type) {
	case outOfTime:
		return nil
	case *bugError:
		return e
	}
	return &bugError{msg: fmt.Sprintf("internal error in %s: %v", who, rec), internal: true}
}

// static is a machine for evaluating expressions that read no machine state, such as a test's assume, under params.
func (prog *Program) static(params []Value) *machine {
	return &machine{r: &run{prog: prog, test: &TestDecl{Params: params}}, decl: &MachineDecl{Name: "assume"}}
}

// evalStatic evaluates e on a machine from static.
func (m *machine) evalStatic(e Expr) (v Value, err error) {
	defer func() {
		if rec := recover(); rec != nil {
			err = errors.New(failure(m, rec).msg)
		}
	}()
	return m.value(e), nil
}

// ---- running handlers ----

// reaction is what the current state does with ev, raised at raisedAt if raised: Do, Goto or Ignore; nil: it halts.
func (m *machine) reaction(ev event, raisedAt Pos) *Trans {
	t := m.state.on(ev.name)
	if t == nil {
		if ev.name == haltEvent {
			return nil
		}
		kind := "machine"
		if m.decl.Spec {
			kind = "spec"
		}
		if raisedAt != (Pos{}) && !m.decl.Spec {
			m.breaks(raisedAt, whatRaised(m.decl.Name, ev.name, m.state.Name), "%s %s can't handle raised event %s in state %s",
				kind, m, ev.name, m.state.Name)
		}
		m.breaks(m.state.Pos, neverReceives(m.decl, m.state, ev.name), "%s %s can't handle event %s in state %s", kind, m, ev.name, m.state.Name)
	}
	m.r.mark(t.part)
	if t.Kind == Defer {
		m.breaks(cmp.Or(raisedAt, t.Pos), whatRaisedDeferred(ev.name, m.state.Name), "raised event %s is deferred in state %s",
			ev.name, m.state.Name)
	}
	return t
}

// arrive moves m to target, whose entry runs next.
func (m *machine) arrive(target *StateDecl) {
	m.tick(target.Pos)
	if m.r.tracing {
		m.r.log("%s enters %s", m, target.Name)
	}
	if m.decl.Scenario && target.Cold && m.state != nil { // a cold start state doesn't count
		m.satisfied = true
	}
	if target.Cold {
		if i := slices.Index(m.r.specs, m); i >= 0 {
			m.r.did.cool(i)
		}
	}
	m.r.mark(target.part)
	m.state = target
}

func (m *machine) halted() {
	if m.r.replay != nil && m.decl.Spec {
		panic(replayStop(fmt.Sprintf("spec %s halts", m)))
	}
	if m.r.tracing {
		m.r.log("%s halts", m)
	}
	m.park = dead
	m.r.told.more = true
	if m == m.r.holder {
		m.r.fixWorld(m)
	}
}

// queued is what m, between steps, does with event ev in its inbox: takes it (Do), drops it (Ignore) or leaves it there (Defer).
func (m *machine) queued(ev string) TransKind {
	if m.park == receiving {
		if m.frames[len(m.frames)-1].takes(ev) {
			return Do
		}
		return Defer
	}
	if t := m.state.On[ev]; t != nil && t.Kind != Goto {
		return t.Kind
	}
	return Do
}

// next is the inbox index of the event m would take now, or -1.
func (m *machine) next() int {
	takes := func(e event) bool {
		if t := m.state.On[e.name]; t != nil && t.Kind == Defer {
			m.r.mark(t.part)
			return false
		}
		return true
	}
	if m.park == receiving {
		fr := m.frames[len(m.frames)-1]
		takes = func(e event) bool { return fr.takes(e.name) }
	}
	i := slices.IndexFunc(m.inbox[m.passed:], takes)
	if i < 0 {
		m.passed = int32(len(m.inbox)) //nolint:gosec // it fits in memory
		return -1
	}
	m.passed += int32(i) //nolint:gosec // as above
	return int(m.passed)
}

func (m *machine) take(i int) event {
	e := m.inbox[i]
	if m.r.dfs == nil {
		if i == 0 && len(m.inbox) > 64 { // a long inbox isn't moved up for each event
			m.inbox[0] = event{}
			m.inbox = m.inbox[1:]
			return e
		}
		m.inbox = slices.Delete(m.inbox, i, i+1)
		return e
	}
	Copy(e.payload) // saved states share the inbox and its payloads
	if i == 0 {
		m.inbox = m.inbox[1:]
	} else {
		m.inbox = slices.Concat(m.inbox[:i], m.inbox[i+1:])
	}
	return e
}

// stepBudget bounds the statements one step may run before it must reach a scheduling point.
const stepBudget = 1 << 20

// tick counts work in the current step, so a loop that never yields is a bug, not a hung checker.
func (m *machine) tick(pos Pos) {
	if m.r.ops++; m.r.ops > stepBudget {
		m.fail(pos, "%s runs %d statements without reaching a scheduling point (infinite loop?)", m, stepBudget)
	}
}

// ---- functions and statements ----

type frame struct {
	locals []Value // by slot; nil until the var statement (or call) sets it
	code   *code
	pc     int      // the instruction it goes on with
	to     int      // the caller's local that gets its result; -1: none
	iters  []eachOf // the foreach loops it is in, the innermost last
}

func (m *machine) eventName(v Value, pos Pos) string {
	name, ok := v.(EventV)
	if !ok {
		m.breaks(pos, whatEvent, "null event")
	}
	return string(name)
}

// target is the id of the machine v, which a send names.
func (m *machine) target(v Value, pos Pos) int {
	to, ok := v.(MachineV)
	if !ok {
		m.breaks(pos, whatTarget, "send to a null machine")
	}
	return to.ID
}

// kindOf is a kind test, which code may make too.
func (e *TestExpr) kindOf(v Value) BoolV {
	m, ok := v.(MachineV)
	return BoolV(ok && !e.Machine.Spec && m.Name == e.Machine.Name)
}

func evString(ev event) string {
	if ev.payload == Null {
		return ev.name
	}
	return ev.name + " " + quoted(ev.payload)
}

// ---- l-values and collections ----

func (m *machine) insertInto(s *InsertStmt, c, key, val Value) {
	switch c := c.(type) {
	case *SeqV:
		i, ok := key.(IntV)
		if !ok || s.Val == nil || i < 0 || int(i) > len(c.Elems) {
			m.breaks(s.Pos, whatInsertAt, "seq insert needs (index in 0..%d, value)", len(c.Elems))
		}
		c.Elems = slices.Insert(c.Elems, int(i), val)
	case *MapV:
		if s.Val == nil {
			m.fail(s.Pos, "map insert needs (key, value)")
		}
		if _, ok := c.Get(key); ok {
			m.breaks(s.Pos, whatNewKey, "map already has key %s", quoted(key))
		}
		c.Put(key, val)
	case *SetV:
		if s.Val != nil {
			m.fail(s.Pos, "set add takes one element")
		}
		c.Add(key)
	default:
		m.fail(s.Pos, "+= on %s", c)
	}
}

func (m *machine) removeFrom(s *RemoveStmt, c, key Value) {
	switch c := c.(type) {
	case *SeqV:
		i := m.index(key, len(c.Elems), s.Pos)
		c.Elems = slices.Delete(c.Elems, i, i+1)
	case *MapV:
		c.Remove(key)
	case *SetV:
		c.Remove(key)
	default:
		m.fail(s.Pos, "-= on %s", c)
	}
}

func (m *machine) index(v Value, n int, pos Pos) int {
	i, ok := v.(IntV)
	if !ok || i < 0 || int(i) >= n {
		m.breaks(pos, whatIndex, "index %s out of range (size %d)", quoted(v), n)
	}
	return int(i)
}

func (m *machine) slotIn(c, k Value, l *IndexExpr) *Value {
	switch c := c.(type) {
	case *SeqV:
		return &c.Elems[m.index(k, len(c.Elems), l.Pos)]
	case *MapV:
		i, ok := c.find(k)
		if !ok {
			m.breaks(l.Pos, whatKey, "map has no key %s", quoted(k))
		}
		return &c.vals[i]
	}
	m.fail(l.Pos, "can't index %s", c)
	return nil
}

// element is v, a tuple, and the index in it that a field or tuple-index expression names.
func (m *machine) element(e Expr, v Value) (*TupleV, int) {
	t, ok := v.(*TupleV)
	if !ok {
		m.fail(e.pos(), "%s is not a tuple", quoted(v))
	}
	switch e := e.(type) {
	case *FieldExpr:
		if i := slices.Index(t.Names, e.Name); i >= 0 {
			return t, i
		}
		m.fail(e.Pos, "tuple %s has no field %s", t, e.Name)
	case *TupleIdxExpr:
		if e.Idx < len(t.Elems) {
			return t, e.Idx
		}
		m.fail(e.Pos, "tuple index %d out of range", e.Idx)
	}
	return nil, 0
}

// ---- expressions ----

// fresh says e gives a value that nothing else holds.
func fresh(e Expr) bool {
	switch e := e.(type) {
	case *LitExpr, *TupleExpr, *DefaultExpr, *BinaryExpr, *UnaryExpr, *NondetExpr, *ThisExpr, *TestExpr:
		return true // or a scalar, which has no holders
	case *CallExpr:
		return e.Pure == nil // a pure function may give its argument back
	}
	return false
}

// bound is the machine e creates.
func (m *machine) bound(e *NewExpr) *MachineDecl {
	d := m.r.test.creates(e)
	if d == nil {
		m.fail(e.Pos, "interface %s is not bound to a machine in test %s", e.Machine, m.r.test.Name)
	}
	return d
}

// lookup is what index expression e reads: c at k.
func (m *machine) lookup(e *IndexExpr, c, k Value) Value {
	switch c := c.(type) {
	case *SeqV:
		return c.Elems[m.index(k, len(c.Elems), e.Pos)]
	case *MapV:
		v, ok := c.Get(k)
		if !ok {
			m.breaks(e.Pos, whatKey, "map has no key %s", quoted(k))
		}
		return v
	case *SetV:
		m.unclosed(e.Pos, "it indexes a set, whose order is open")
		return c.Elems()[m.index(k, c.Len(), e.Pos)]
	case StrV:
		return StrV(string(c)[m.index(k, len(c), e.Pos)])
	}
	m.fail(e.Pos, "can't index %s", c)
	return nil
}

// negate is -x, for e.
func (m *machine) negate(e *UnaryExpr, x Value) Value {
	switch x := x.(type) {
	case IntV:
		return -x
	case FloatV:
		return -x
	}
	m.fail(e.Pos, "bad operand for %s", e.Op)
	return nil
}

// hasKey says map y has key k; keys is the call of keys that names y.
func (m *machine) hasKey(keys *CallExpr, y, k Value) bool {
	mp, ok := y.(*MapV)
	if !ok {
		m.fail(keys.Pos, "keys needs a map, got %s", y)
	}
	_, has := mp.Get(k)
	return has
}

// pure is pure function e.Pure at args.
func (m *machine) pure(e *CallExpr, args []Value) Value {
	d := e.Pure
	switch {
	case d.Body != nil:
		if d.verifyOnly != nil && m.r.replay == nil {
			m.fail(e.Pos, "pure function %s only runs in pogo verify: its body has a proof expression at %s", e.Name, d.verifyOnly.pos())
		}
		return m.pureCall(d, args)
	case m.r.replay != nil:
		return m.r.replay.saw(m.r.replay.pure(d, args))
	case m.r.pures == nil:
		m.fail(e.Pos, "pure function %s only runs in pogo verify", e.Name)
	case m.r.world == nil:
		why := ""
		if m.decl.Spec {
			why = " (a spec's start entry runs before main's: read it in a handler, or have main announce it)"
		}
		m.fail(e.Pos, "pure function %s is called before the test's main ends its start entry, which fixes the values of pure functions without a body%s", e.Name, why)
	}
	return m.worldPure(e, args)
}

// assumed evaluates assumption c. Replaying, one the interpreter can't evaluate holds: the model's step met it. The explicit
// search has no model's step, and stops there.
func (m *machine) assumed(c holds, fr *frame) (ok bool) {
	if m.r.replay == nil || m.r.replay.pick != nil {
		return c(m, fr)
	}
	defer func() {
		if rec := recover(); rec != nil {
			if _, proof := rec.(proofOnly); !proof {
				panic(rec)
			}
			ok = true
		}
	}()
	return c(m, fr)
}

// operate applies e's operator to x and y: any but those that give a bool for operands of every type.
func (m *machine) operate(e *BinaryExpr, x, y Value) Value {
	if e.Op == "in" {
		switch c := y.(type) {
		case *SetV:
			return BoolV(c.Has(x))
		case *MapV:
			_, ok := c.Get(x)
			return BoolV(ok)
		case *SeqV:
			return BoolV(slices.ContainsFunc(c.Elems, func(v Value) bool { return Equal(v, x) }))
		}
		m.fail(e.Pos, "in needs a set, map or seq, got %s", y)
	}
	var v Value
	ok := false
	switch a := x.(type) {
	case IntV:
		if b, same := y.(IntV); same {
			if e.Op == "/" || e.Op == "%" {
				if b == 0 {
					m.breaks(e.Pos, whatDivisor, "division by zero")
				}
				if e.Op == "/" {
					return a / b
				}
				return a % b
			}
			v, ok = arith(e.Op, a, b)
		}
	case FloatV:
		if b, same := y.(FloatV); same {
			switch e.Op {
			case "/":
				return a / b
			case "%":
				return FloatV(math.Mod(float64(a), float64(b)))
			}
			v, ok = arith(e.Op, a, b)
		}
	case StrV:
		if b, same := y.(StrV); same {
			v, ok = compare(e.Op, a, b)
		}
	}
	if !ok {
		m.fail(e.Pos, "bad operands for %s: %s and %s", e.Op, quoted(x), quoted(y))
	}
	return v
}

// flips says e is only $s, or only $$s (fair), joined by && and ||.
func flips(e Expr) (fair, ok bool) {
	switch e := e.(type) {
	case *NondetExpr:
		return e.Fair, true
	case *BinaryExpr:
		if e.Op != "&&" && e.Op != "||" {
			return false, false
		}
		x, okX := flips(e.X)
		y, okY := flips(e.Y)
		return x, okX && okY && x == y
	}
	return false, false
}

// compare applies + and the comparisons, which ints, floats and strings share.
func compare[T interface {
	IntV | FloatV | StrV
	Value
}](op string, a, b T) (Value, bool) {
	switch op {
	case "+":
		return a + b, true
	case "<":
		return BoolV(a < b), true
	case ">":
		return BoolV(a > b), true
	case "<=":
		return BoolV(a <= b), true
	case ">=":
		return BoolV(a >= b), true
	}
	return nil, false
}

func arith[T interface {
	IntV | FloatV
	Value
}](op string, a, b T) (Value, bool) {
	switch op {
	case "-":
		return a - b, true
	case "*":
		return a * b, true
	}
	return compare(op, a, b)
}

// cast applies `to` (convert int, float and enum values) or `as` (check the value already has the type).
func (m *machine) cast(v Value, e *CastExpr) Value {
	if e.To {
		nt, _ := underlying(e.T).(*NamedType)
		switch x := v.(type) {
		case IntV:
			switch {
			case nt == nil:
			case nt.Name == typeFloat:
				return FloatV(x)
			case nt.Enum != nil:
				if j := slices.Index(nt.Enum.Values, int64(x)); j >= 0 {
					return EnumV{Enum: nt.Enum, I: j}
				}
				m.fail(e.Pos, "%d is not a value of enum %s", x, nt.Enum.Name)
			}
		case FloatV:
			if nt != nil && nt.Name == typeInt {
				return IntV(x)
			}
		case EnumV:
			if nt != nil && nt.Name == typeInt {
				return IntV(x.Enum.Values[x.I])
			}
		}
	}
	if !Conforms(v, e.T) {
		m.breaks(e.Pos, whatCast(newChecker(m.r.prog).typ(e.T)), "%s is not a value of the cast's type", quoted(v))
	}
	return v
}

func (m *machine) builtin(name string, args []Value, pos Pos) Value {
	switch name {
	case builtinKeys, builtinValues:
		m.unclosed(pos, "keys and values give a seq in an order that is open")
		if len(args) == 1 {
			if c, ok := args[0].(*MapV); ok {
				if name == builtinValues { // values may be written in place, keys never
					return &SeqV{Elems: shareClone(c.Vals())}
				}
				return c.keySeq()
			}
		}
	case builtinChoose:
		return m.choose(args, pos)
	case builtinFormat:
		if m.r.closed != nil && slices.ContainsFunc(args, holdsCollection) {
			m.unclosed(pos, "it formats a set or map, whose order is open")
		}
		if len(args) >= 1 {
			if s, ok := args[0].(StrV); ok {
				text := StrV(format(string(s), args[1:]))
				if m.r.replay != nil {
					m.r.replay.formats(args, text, pos)
				}
				return text
			}
		}
	}
	m.fail(pos, "bad arguments to %s", name)
	return nil
}

const maxChoices = 10000 // P's limit on one choose

// choose(n) picks from 0..n-1 (0 when n is 0), choose(c) an element of a collection, choose() a bool. With a second
// collection, a run that forever comes back to offer one of its values in the first takes it sometime.
func (m *machine) choose(args []Value, pos Pos) Value {
	if len(args) == 0 {
		return m.nondet(false, pos)
	}
	n, from := 0, []Value(nil)
	switch c := args[0].(type) {
	case IntV:
		if c == 0 {
			return IntV(0)
		}
		n = int(c)
	default:
		var ok bool
		if from, ok = elemsOf(c); !ok {
			m.fail(pos, "choose needs an int or a collection")
		}
		n = len(from)
	}
	if n <= 0 || n > maxChoices {
		m.breaks(pos, whatChoose, "choose from %d values: need 1..%d", n, maxChoices)
	}
	var i int
	switch {
	case m.r.closed != nil:
		i = m.r.closed.choice(n)
	case m.r.replay != nil:
		i = m.r.replay.index(from, n, pos)
	default:
		i = m.pick(n)
		if len(args) > 1 && m.r.dfs != nil {
			m.r.dfs.fairChoice(pos, args[1], from, from[i])
		}
		if from == nil {
			m.chose(IntV(i), nil, pos)
		} else {
			m.chose(from[i], args[0], pos)
		}
	}
	if from == nil {
		return IntV(i)
	}
	return Copy(from[i])
}

// format replaces {0}, {1}, ... with the arguments.
func format(s string, args []Value) string {
	var b strings.Builder
	b.Grow(len(s) + 16*len(args)) // most arguments are short: one allocation, not one per doubling
	for i := 0; i < len(s); i++ {
		if s[i] == '{' {
			if j := strings.IndexByte(s[i:], '}'); j > 1 {
				if n, err := strconv.Atoi(s[i+1 : i+j]); err == nil && n < len(args) {
					write(&b, args[n], false)
					i += j
					continue
				}
			}
		}
		b.WriteByte(s[i])
	}
	return b.String()
}

// keysCall is e as a call of the builtin keys, else nil.
func keysCall(e Expr) *CallExpr { return builtinCall(e, builtinKeys) }

// sizeofCall is e as a call of the builtin sizeof, else nil.
func sizeofCall(e Expr) *CallExpr { return builtinCall(e, builtinSizeof) }

// builtinCall is e as a one-argument call of builtin name, else nil.
func builtinCall(e Expr, name string) *CallExpr { return builtinOf(e, name, 1) }

// builtinOf is builtinCall with n arguments.
func builtinOf(e Expr, name string, n int) *CallExpr {
	if c, ok := e.(*CallExpr); ok && c.Name == name && c.Fun == nil && c.Pure == nil && len(c.Args) == n {
		return c
	}
	return nil
}
