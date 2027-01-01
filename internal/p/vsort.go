package p

import (
	"fmt"
	"maps"
	"math"
	"slices"
	"strconv"
	"strings"

	"github.com/pogo-p/pogo/internal/smt"
)

// The verifier's vocabulary in SMT-LIB: machine references are an uninterpreted sort, and every message or goto
// a machine has been sent is a label (target, action, count) in the sets sent and received. Names are |quoted| and
// joined with dots, which P identifiers never contain.

// SMT-LIB's Booleans.
var (
	smtTrue  = atom("true")
	smtFalse = atom("false")
)

func sym(parts ...string) string { return "|" + strings.Join(parts, ".") + "|" }

const (
	sortM     = "|M|"                        // machine references
	sortMs    = "(Array " + sortM + " Bool)" // sets of them
	sortInt   = "Int"
	sortReal  = "Real"
	sortStr   = "String"
	sortFloat = "(_ FloatingPoint 11 53)" // P's float is a double
	sortLabel = "|Label|"                 // a sent event or goto: target, action, count
	// sortLabels is a set of labels, as sent and received are; noLabels is the empty one.
	sortLabels = "(Array " + sortLabel + " Bool)"
	sortAct    = "|Action|"
	sortKind   = "|Kind|" // a machine reference's machine
	sortAny    = "|Any|"  // P's any: null, or a value of one of the sorts wrapped in it
	sortNull   = "|Null|" // the type of the literal null, before it converts to the type it stands for
)

var (
	noLabels = app("(as const "+sortLabels+")", smtFalse)
	anyNull  = atom("|any.null|")
	nullVal  = atom("|null|")
	nullM    = con("default", "M") // P's null as a machine reference
)

// unsupported is an error for what the verifier can't encode.
func unsupported(pos Pos, format string, args ...any) *Error {
	return errAt(pos, "the verifier can't handle "+format, args...)
}

// sorts names an SMT sort for each P type and collects the datatypes they need.
type sorts struct {
	prog     *Program
	c        *checker // converts declared types
	tuples   interned[*ty]
	options  interned[string]      // by value sort
	seqs     interned[*ty]         // seq datatypes, by element sort: an element type of each
	seqOfs   interned[string]      // the functions from SMT seqs of keys to P seqs, by seq number
	empties  interned[*ty]         // arrays holding a default that isn't a value (a machine's), by element sort
	anys     interned[*ty]         // the types wrapped in any, by sort, unkinded
	params   interned[string]      // the sorts of the test parameters used, by name
	recvIn   map[*MachineDecl]bool // machines that may receive
	recvs    interned[*recvPoint]
	awaited  interned[awaited]   // what rules ask with `waiting m for eX`
	boxes    interned[string]    // array sorts boxed to key an array
	casts    interned[struct{}]  // by "from->to" collection sorts
	castDefs []string            // each cast function's declarations and axioms
	keyFns   interned[[2]string] // by collection sort: its collection and key sorts
	tails    map[*FunDecl]*Block // tail-recursive functions as loops
	lowers   map[Stmt]Stmt       // statements with their calls that may wait taken out
	temps    int                 // temporaries lowering made
	mods     map[modKey]modified // what statements may change
	sent     []string            // the events that the program sends, once there is an unrolling
	recasts  map[*PureDecl]bool
	used     interned[string]    // sortAny and sortNull, once used
	foreign  interned[string]    // the foreign types used
	ctors    map[string]ctor     // each datatype constructor, by name without bars: what it means in P
	finite   map[string][]string // the sorts of constants only (enums, kinds, states), by name without bars
}

// ctor is what a datatype constructor means in P, to read models back.
type ctor struct {
	val        Value        // a constant's value; for an action, its name
	machine    *MachineDecl // for a machine kind
	tuple      *ty          // for a tuple
	payload    Value        // an event's, by default
	goTo       bool         // a goto's action
	some, none bool         // an option's, or any's
	seq        bool         // a seq's: its length and elements
	sels       []string     // a seq's, tuple's, option's or any's selectors: model values holding arrays compare through them
	is         string       // with sels, the constructor a tester checks first (an option's some, any's); "": the only one
}

func newSorts(prog *Program) *sorts {
	return &sorts{prog: prog, c: newChecker(prog), ctors: map[string]ctor{}}
}

// interned numbers values by key, in the order first added. Worlds encode at once: all their keys are added by then, so they only read.
type interned[V any] struct {
	idx  map[string]int
	list []V
}

// add is key's number, adding v for it if new (then old is false).
func (t *interned[V]) add(key string, v V) (k int, old bool) {
	if k, ok := t.idx[key]; ok {
		return k, true
	}
	if t.idx == nil {
		t.idx = map[string]int{}
	}
	t.idx[key] = len(t.list)
	t.list = append(t.list, v)
	return len(t.list) - 1, false
}

func (s *sorts) ty(t Type) *ty { return s.c.typ(t) }

// of is t's sort; pos places the error for a type the verifier can't encode.
func (s *sorts) of(t *ty, pos Pos) string {
	switch t.kind {
	case kInt:
		return sortInt
	case kBool:
		return "Bool"
	case kMachine, kPerm:
		return sortM
	case kString:
		return sortStr
	case kFloat:
		return sortFloat
	case kEvent:
		return sortLabel
	case kEnum:
		return sym("E", t.enum.Name)
	case kForeign:
		s.foreign.add(t.name, t.name)
		return sym("F", t.name)
	case kSet:
		return "(Array " + s.keySort(t.elem, pos) + " Bool)"
	case kMap:
		return "(Array " + s.keySort(t.key, pos) + " " + s.option(s.of(t.elem, pos)) + ")"
	case kSeq:
		return sym("Q", s.seqN(t, pos))
	case kAny:
		s.used.add(sortAny, sortAny)
		return sortAny
	case kNull:
		s.used.add(sortNull, sortNull)
		return sortNull
	case kTuple, kNamed:
		return sym("T", strconv.Itoa(s.tuple(t, pos)))
	default: // data
		panic(unsupported(pos, "values of type %s", t))
	}
}

// tuple numbers a tuple type by its field names and sorts.
func (s *sorts) tuple(t *ty, pos Pos) int {
	parts := make([]string, len(t.elems))
	for i, e := range t.elems {
		parts[i] = s.of(e, pos)
		if t.names != nil {
			parts[i] = t.names[i] + ":" + parts[i]
		}
	}
	key := strings.Join(parts, ",")
	if t.names == nil {
		key = "#" + key
	}
	k, _ := s.tuples.add(key, t)
	return k
}

// option is the sort holding some value of sort v or none, a map's values.
func (s *sorts) option(v string) string {
	k, _ := s.options.add(v, v)
	return sym("O", strconv.Itoa(k))
}

func (s *sorts) optionN(v string) string { return strconv.Itoa(s.options.idx[v]) }

// A P seq is its length and an array, so removing or inserting shifts indexes, not SMT seq splicing cvc5 can't follow;
// past the length the array holds the element default, so datatype equality is P's.

// seqN numbers the datatype for seq type t by its element sort.
func (s *sorts) seqN(t *ty, pos Pos) string {
	k, _ := s.seqs.add(s.of(t.elem, pos), t.elem)
	return strconv.Itoa(k)
}

// mkSeq is the seq of type t with length n and elements arr.
func (s *sorts) mkSeq(t *ty, n, arr term, pos Pos) term {
	return app(sym("mkQ", s.seqN(t, pos)), n, arr)
}

// arrOf is the sort of a seq's array of elements of type e.
func (s *sorts) arrOf(e *ty, pos Pos) string { return "(Array Int " + s.of(e, pos) + ")" }

// seqLen and seqArr are seq q's length and array of elements; seqAt is its element i.
func (s *sorts) seqLen(t *ty, q term, pos Pos) term { return app(sym("len", s.seqN(t, pos)), q) }
func (s *sorts) seqArr(t *ty, q term, pos Pos) term { return app(sym("arr", s.seqN(t, pos)), q) }
func (s *sorts) seqAt(t *ty, q, i term, pos Pos) term {
	return sel(s.seqArr(t, q, pos), i)
}

// seqHas says seq q has element v.
func (s *sorts) seqHas(t *ty, q, v term, pos Pos) term {
	j := boundVar("j")
	return quant("exists", []term{j}, []string{sortInt}, and(inRange(j, s.seqLen(t, q, pos)), eq(s.seqAt(t, q, j, pos), v)))
}

// wellFormed says q, of seq type t, is one a program can hold: a length not negative, defaults past it.
func (s *sorts) wellFormed(t *ty, q term, pos Pos) term {
	n, arr, j := s.seqLen(t, q, pos), s.seqArr(t, q, pos), boundVar("j")
	outside := not(inRange(j, n))
	return and(app(">=", n, atom("0")),
		quantPat([]term{j}, []string{sortInt}, implies(outside, eq(sel(arr, j), s.zero(t.elem, pos))), sel(arr, j)))
}

// wellFormedAs is wellFormed for a value of sort, true unless a seq's.
func (s *sorts) wellFormedAs(sort string, q term) term {
	if !strings.HasPrefix(sort, "|Q.") {
		return smtTrue
	}
	k, _ := strconv.Atoi(strings.TrimSuffix(strings.TrimPrefix(sort, "|Q."), "|"))
	return s.wellFormed(&ty{kind: kSeq, elem: s.seqs.list[k]}, q, Pos{})
}

// seqOf is the function from an SMT seq of elements of type e (a collection's keys) to the P seq of them; each
// query defines it where used (exec.seqOfKeys).
func (s *sorts) seqOf(e *ty, pos Pos) string {
	t := &ty{kind: kSeq, elem: e}
	n := s.seqN(t, pos)
	s.seqOfs.add(n, n)
	return sym("seqof", n)
}

// emptyArr is the array holding e's default at every index. A constant array needs a value, which a machine's
// default isn't: those are constants, defined in the prelude.
func (s *sorts) emptyArr(e *ty, pos Pos) term {
	z, es := s.zero(e, pos), s.of(e, pos)
	if !hasDefault(z, false) {
		return app("(as const "+s.arrOf(e, pos)+")", z)
	}
	k, _ := s.empties.add(es, e)
	return con("empty", strconv.Itoa(k))
}

// hasDefault says z holds a default or an empty array that is a constant, not a value. In a finite world every default is a value.
func hasDefault(z term, finite bool) bool {
	return !finite && strings.HasPrefix(z.text, "|default.") || strings.HasPrefix(z.text, "|empty.") ||
		slices.ContainsFunc(z.args, func(a term) bool { return hasDefault(a, finite) })
}

// eventVal is P's value of event ev: a label of it alone (no target, the default payload, count 0).
func (s *sorts) eventVal(ev string, pos Pos) term {
	if _, ok := s.prog.Events[ev]; !ok || ev == nullEvent {
		panic(unsupported(pos, "the event %s as a value", ev))
	}
	act := con("ev", ev)
	if p := s.payload(ev); p != nil {
		act = app(sym("ev", ev), s.zero(p, pos))
	}
	return label(nullM, act, atom("0"))
}

// noMessage says label x is a value a program can hold: null or an event, not a message, which only proofs speak of.
func (s *sorts) noMessage(x term, pos Pos) term {
	is := []term{eq(x, s.zero(tyEvent, pos))}
	for _, ev := range s.events() {
		is = append(is, eq(x, s.eventVal(ev, pos)))
	}
	return or(is...)
}

// keysFn is the function from a collection of sort coll, keyed by sort key, to the seq of its keys.
func (s *sorts) keysFn(coll, key string) string {
	k, _ := s.keyFns.add(coll, [2]string{coll, key})
	return sym("keys", strconv.Itoa(k))
}

// cast is v of type from as type to: whether it is a value of to, as P's as checks, and its encoding there. A value
// goes into any and comes out of it if it holds that sort; null becomes the type's default; tuples cast element by
// element, collections through a function doing so; a one-element tuple unwraps or wraps as P does for payloads.
func (s *sorts) cast(v term, from, to *ty, pos Pos) (ok, val term) {
	if from.kind == kNull {
		return smtTrue, s.zero(to, pos)
	}
	fs, ts := s.of(from, pos), s.of(to, pos)
	isTuple := func(t *ty) bool { return t.kind == kTuple || t.kind == kNamed }
	single := func(t *ty, so string) bool { return isTuple(t) && len(t.elems) == 1 && s.of(t.elems[0], pos) == so }
	switch {
	case fs == ts:
		return smtTrue, v
	case to.kind == kAny:
		mk, _, _ := s.wrap(from, pos)
		if nullable(from) { // its default is null, and stays null in any
			return smtTrue, ite(eq(v, s.zero(from, pos)), anyNull, app(mk, v))
		}
		return smtTrue, app(mk, v)
	case from.kind == kAny:
		_, is, un := s.wrap(to, pos)
		ok, val = app(is, v), app(un, v)
		if nullable(to) {
			ok, val = or(ok, eq(v, anyNull)), ite(eq(v, anyNull), s.zero(to, pos), val)
		}
		return ok, val
	case single(to, fs):
		return smtTrue, s.mkTuple(to, []term{v}, pos)
	case single(from, ts):
		return smtTrue, s.field(from, 0, v, pos)
	case isTuple(from) && isTuple(to) && len(from.elems) == len(to.elems):
		oks, elems := []term{}, make([]term, len(to.elems))
		for i := range to.elems {
			var o term
			o, elems[i] = s.cast(s.field(from, i, v, pos), from.elems[i], to.elems[i], pos)
			oks = append(oks, o)
		}
		return and(oks...), s.mkTuple(to, elems, pos)
	case from.kind == to.kind && (from.kind == kSeq || from.kind == kSet || from.kind == kMap):
		f, okf := s.castFn(from, to, pos)
		return app(okf, v), app(f, v)
	}
	panic(unsupported(pos, "casting %s to %s", from, to))
}

// castFn is the function casting collections of type from to type to, element by element, and the one saying whether
// every element casts.
func (s *sorts) castFn(from, to *ty, pos Pos) (f, ok string) {
	fs, ts := s.of(from, pos), s.of(to, pos)
	k, done := s.casts.add(fs+"->"+ts, struct{}{})
	n := strconv.Itoa(k)
	f, ok = sym("cast", n), sym("castok", n)
	if done {
		return f, ok
	}
	a := atom(sym("a", n)) // bound by the axioms below
	var body, okBody term
	switch from.kind {
	case kSeq: // past the length, to's default
		i := boundVar(sym("i", n))
		in := inRange(i, s.seqLen(from, a, pos))
		o, e := s.cast(s.seqAt(from, a, i, pos), from.elem, to.elem, pos)
		fa := app(f, a)
		body = and(eq(s.seqLen(to, fa, pos), s.seqLen(from, a, pos)),
			quantPat([]term{i}, []string{sortInt}, eq(s.seqAt(to, fa, i, pos), ite(in, e, s.zero(to.elem, pos))), s.seqAt(to, fa, i, pos)))
		okBody = forall(i, sortInt, implies(in, o))
	default: // a set or map: to's key y holds what from has at y, or at the key y wraps
		y := boundVar(sym("y", n))
		fk, tk := keyOf(from), keyOf(to)
		has, at, keysOK := smtTrue, y, smtTrue
		switch {
		case s.of(fk, pos) == s.of(tk, pos):
		case tk.kind == kAny && fk.kind != kNull: // into any: null is any's own, not a wrapped default
			_, is, un := s.wrap(fk, pos)
			has, at = app(is, y), s.toKey(fk, app(un, y), pos)
			if nullable(fk) {
				zero := s.zero(fk, pos)
				has = or(eq(y, anyNull), and(has, not(eq(app(un, y), zero))))
				at = ite(eq(y, anyNull), s.toKey(fk, zero, pos), at)
			}
		case fk.kind == kAny && tk.kind != kNull: // out of any: every key of from must hold a value of tk
			mk, is, _ := s.wrap(tk, pos)
			v := s.fromKey(tk, y, pos)
			at = app(mk, v)
			x := boundVar(sym("x", n))
			isKey := app(is, x)
			if nullable(tk) {
				at, isKey = ite(eq(v, s.zero(tk, pos)), anyNull, at), or(isKey, eq(x, anyNull))
			}
			in := sel(a, x)
			if from.kind == kMap {
				in = isSome(s.of(from.elem, pos), in, s)
			}
			keysOK = forall(x, sortAny, implies(in, isKey))
		default:
			panic(unsupported(pos, "casting %s to %s", from, to))
		}
		got := sel(a, at)
		val, o := and(has, got), smtTrue
		if from.kind == kMap {
			fv, tv := s.of(from.elem, pos), s.of(to.elem, pos)
			present := and(has, isSome(fv, got, s))
			var e term
			o, e = s.cast(optVal(fv, got, s), from.elem, to.elem, pos)
			o, val = implies(present, o), ite(present, some(tv, e, s), none(tv, s))
		}
		tks := s.keySort(tk, pos)
		body, okBody = forall(y, tks, eq(sel(app(f, a), y), val)), keysOK
		if o != smtTrue {
			okBody = and(forall(y, tks, o), keysOK)
		}
	}
	axiom := func(body, pattern term) string { // a, bound here: quantifiers don't carry patterns
		return "(assert (forall ((" + a.text + " " + fs + ")) (! " + body.String() + " :pattern (" + pattern.String() + "))))"
	}
	oka := app(ok, a)
	s.castDefs = append(s.castDefs, "(declare-fun "+f+" ("+fs+") "+ts+")", "(declare-fun "+ok+" ("+fs+") Bool)",
		axiom(body, app(f, a)), axiom(eq(oka, okBody), oka))
	return f, ok
}

// keySort is the sort of an array index standing for P type t: a set or map is boxed in a datatype, as cvc5 doesn't
// index arrays by arrays.
func (s *sorts) keySort(t *ty, pos Pos) string {
	if k, ok := s.box(t, pos); ok {
		return sym("K", k)
	}
	return s.of(t, pos)
}

// box is the number of the box for keys of type t, if a set or map.
func (s *sorts) box(t *ty, pos Pos) (string, bool) {
	if t.kind != kSet && t.kind != kMap {
		return "", false
	}
	v := s.of(t, pos)
	k, _ := s.boxes.add(v, v)
	return strconv.Itoa(k), true
}

// toKey is P value v of type t as an array index; fromKey is the reverse.
func (s *sorts) toKey(t *ty, v term, pos Pos) term {
	if k, ok := s.box(t, pos); ok {
		return app(sym("box", k), v)
	}
	return v
}

func (s *sorts) fromKey(t *ty, v term, pos Pos) term {
	if k, ok := s.box(t, pos); ok {
		return app(sym("unbox", k), v)
	}
	return v
}

// has says set or map c, of type t, has key k (an array index).
func (s *sorts) has(c term, t *ty, k term, pos Pos) term {
	if t.kind == kMap {
		return isSome(s.of(t.elem, pos), sel(c, k), s)
	}
	return sel(c, k)
}

// wrap is the constructor putting a value of type t into any, and its tester and accessor.
func (s *sorts) wrap(t *ty, pos Pos) (mk, is, un string) {
	sort := s.of(t, pos)
	k, ok := s.anys.idx[sort]
	if !ok {
		k, _ = s.anys.add(sort, unkinded(t))
	}
	s.used.add(sortAny, sortAny)
	n := strconv.Itoa(k)
	return sym("any", n), "(_ is " + sym("any", n) + ")", sym("unany", n)
}

// tyNested is an any inside a value that any wraps.
var tyNested = &ty{kind: kAny, name: "nested"}

// unkinded is t as any holds it: its machines are of any kind, and any itself in it is nested.
func unkinded(t *ty) *ty {
	if t == nil {
		return nil
	}
	switch t.kind {
	case kPerm:
		return tyMach
	case kEvent:
		return tyEvent
	case kAny:
		return tyNested
	default:
	}
	u := *t
	u.elem, u.key, u.elems = unkinded(t.elem), unkinded(t.key), slices.Clone(t.elems)
	for i, e := range u.elems {
		u.elems[i] = unkinded(e)
	}
	return &u
}

// holdsOthers says t is a collection or a tuple.
func (t *ty) holdsOthers() bool {
	return t.kind == kSeq || t.kind == kSet || t.kind == kMap || t.kind == kTuple || t.kind == kNamed
}

func some(v string, x term, s *sorts) term { return app(sym("some", s.optionN(v)), x) }
func none(v string, s *sorts) term         { return con("none", s.optionN(v)) }
func isSome(v string, x term, s *sorts) term {
	return app("(_ is "+sym("some", s.optionN(v))+")", x)
}
func optVal(v string, x term, s *sorts) term { return app(sym("val", s.optionN(v)), x) }

// isEmpty says set or map c, of sort, has no key, one by one: cvc5 fails on some queries with a constant array.
func isEmpty(c term, sort string) term {
	sp := strings.LastIndexByte(sort, ' ') // (Array key Bool), or a map's (Array key |O.n|)
	k, val := boundVar("k"), strings.TrimSuffix(sort[sp+1:], ")")
	empty := not(sel(c, k))
	if val != "Bool" {
		empty = eq(sel(c, k), atom(strings.Replace(val, "|O.", "|none.", 1)))
	}
	return forall(k, sort[len("(Array "):sp], empty)
}

// field selects tuple field i.
func (s *sorts) field(t *ty, i int, x term, pos Pos) term {
	return app(sym("T", strconv.Itoa(s.tuple(t, pos)), strconv.Itoa(i)), x)
}

func (s *sorts) mkTuple(t *ty, elems []term, pos Pos) term {
	if len(elems) == 0 {
		return con("mkT", strconv.Itoa(s.tuple(t, pos)))
	}
	return app(sym("mkT", strconv.Itoa(s.tuple(t, pos))), elems...)
}

// zero is P's default value of t.
func (s *sorts) zero(t *ty, pos Pos) term {
	switch t.kind {
	case kInt:
		return atom("0")
	case kBool:
		return smtFalse
	case kMachine, kPerm:
		return nullM
	case kString:
		return atom(`""`)
	case kFloat:
		return atom("(_ +zero 11 53)")
	case kEvent:
		return con("default", "Label")
	case kEnum: // P's default is the element with the lowest value
		return con("e", t.enum.Name, t.enum.Elems[t.enum.Default()])
	case kForeign:
		s.foreign.add(t.name, t.name)
		return con("default", "F", t.name)
	case kSet:
		return app("(as const "+s.of(t, pos)+")", smtFalse)
	case kMap:
		v := s.of(t.elem, pos)
		return app("(as const "+s.of(t, pos)+")", none(v, s))
	case kSeq:
		return s.mkSeq(t, atom("0"), s.emptyArr(t.elem, pos), pos)
	case kAny:
		s.used.add(sortAny, sortAny)
		return anyNull
	case kNull:
		s.used.add(sortNull, sortNull)
		return nullVal
	case kTuple, kNamed:
		elems := make([]term, len(t.elems))
		for i, e := range t.elems {
			elems[i] = s.zero(e, pos)
		}
		return s.mkTuple(t, elems, pos)
	default:
		panic(unsupported(pos, "default values of type %s", t))
	}
}

// strLit is a string literal: printable ASCII as is, the rest escaped.
func strLit(lit string, pos Pos) term {
	q, err := smt.String(lit)
	if err != nil {
		panic(unsupported(pos, "%v", err))
	}
	return atom(q)
}

// floatLit is the double f exactly, by its bits.
func floatLit(f float64) term {
	bits := math.Float64bits(f)
	return atom(fmt.Sprintf("(fp #b%01b #b%011b #b%052b)", bits>>63, bits>>52&0x7FF, bits&(1<<52-1)))
}

// machines are the program's machines, specs excluded.
func (s *sorts) machines() []*MachineDecl {
	return slices.DeleteFunc(slices.Clone(s.prog.Machines), func(m *MachineDecl) bool { return m.Spec })
}

func (s *sorts) specs() []*MachineDecl {
	return slices.DeleteFunc(slices.Clone(s.prog.Machines), func(m *MachineDecl) bool { return !m.Spec })
}

// events are the events a label's action can carry.
func (s *sorts) events() []string {
	return slices.DeleteFunc(slices.Sorted(maps.Keys(s.prog.Events)), func(e string) bool { return e == nullEvent })
}

// payload is ev's payload type; nil when it carries none.
func (s *sorts) payload(ev string) *ty { return nonNull(s.c.evPayload(ev)) }

// entryArg is the type st's entry takes; nil when it takes none.
func (s *sorts) entryArg(st *StateDecl) *ty { return nonNull(s.c.entryPayload(st)) }

func nonNull(t *ty) *ty {
	if t.kind == kNull {
		return nil
	}
	return t
}

// prelude declares every sort and datatype, then the functions shared by all queries. Call it after encoding
// everything, so every sort used has been seen. A finite world declares its machines itself. Null is a value there, of
// foreign types too: a search asks what a model's values are.
func (s *sorts) prelude(pures []string, axioms []term, finite bool) []string {
	var out []string
	if finite {
		s.ctors[bare(nullM.text)] = ctor{val: NullV{}}
	} else {
		out = append(out, "(declare-sort "+sortM+" 0)", "(declare-const "+nullM.text+" "+sortM+")")
	}
	for _, f := range slices.Sorted(slices.Values(s.foreign.list)) {
		if !finite {
			out = append(out, "(declare-sort "+sym("F", f)+" 0)")
			continue
		}
		null, val, raw := sym("default", "F", f), sym("val", "F", f), sym("raw", "F", f)
		out = append(out, "(declare-sort "+sym("value", f)+" 0)",
			"(declare-datatypes (("+sym("F", f)+" 0)) ((("+null+") ("+val+" ("+raw+" "+sym("value", f)+")))))")
		s.ctors[bare(null)], s.ctors[bare(val)] = ctor{none: true}, ctor{some: true, sels: []string{raw}, is: val}
	}
	// The actions' payload sorts are computed first, so every tuple and option they need is numbered.
	var acts []string
	for _, ev := range s.events() {
		s.ctors[bare(sym("ev", ev))] = ctor{val: EventV(ev), payload: Default(s.prog.Events[ev].Payload)}
		if p := s.payload(ev); p != nil {
			acts = append(acts, "("+sym("ev", ev)+" ("+sym("pay", ev)+" "+s.of(p, s.prog.Events[ev].Pos)+"))")
		} else {
			acts = append(acts, sym("ev", ev))
		}
	}
	for _, m := range s.machines() {
		for _, st := range m.States {
			s.ctors[bare(sym("go", m.Name, st.Name))] = ctor{val: StrV("goto " + st.Name), goTo: true}
			if a := s.entryArg(st); a != nil {
				acts = append(acts, "("+sym("go", m.Name, st.Name)+" ("+sym("arg", m.Name, st.Name)+" "+s.of(a, st.Pos)+"))")
			} else {
				acts = append(acts, sym("go", m.Name, st.Name))
			}
		}
	}
	var names, bodies []string
	add := func(name string, ctors ...string) {
		names = append(names, "("+name+" 0)")
		bodies = append(bodies, "("+strings.Join(ctors, " ")+")")
	}
	s.finite = map[string][]string{}
	constants := func(name string, ctors ...string) { // a datatype of constants: its values can be spelled out
		add(name, ctors...)
		for _, c := range ctors {
			s.finite[bare(name)] = append(s.finite[bare(name)], bare(strings.Trim(c, "()")))
		}
	}
	enumCtor := func(c string) string { return "(" + c + ")" }
	for _, n := range slices.Sorted(maps.Keys(s.prog.Enums)) {
		e := s.prog.Enums[n]
		var cs []string
		for i, el := range e.Elems {
			s.ctors[bare(sym("e", n, el))] = ctor{val: EnumV{e, i}}
			cs = append(cs, enumCtor(sym("e", n, el)))
		}
		constants(sym("E", n), cs...)
	}
	var kinds []string
	for _, m := range s.machines() {
		s.ctors[bare(sym("k", m.Name))] = ctor{val: StrV(m.Name), machine: m}
		kinds = append(kinds, enumCtor(sym("k", m.Name)))
	}
	if len(kinds) > 0 { // and null's: no machine is null
		constants(sortKind, append(kinds, enumCtor(sym("k", kindNull)))...)
	}
	for _, m := range s.prog.Machines {
		var cs []string
		for _, st := range m.States {
			s.ctors[bare(sym("s", m.Name, st.Name))] = ctor{val: StrV(st.Name)}
			cs = append(cs, enumCtor(sym("s", m.Name, st.Name)))
		}
		constants(sym("S", m.Name), cs...)
	}
	var actCtors []string
	for _, a := range acts {
		if !strings.HasPrefix(a, "(") {
			a = "(" + a + ")"
		}
		actCtors = append(actCtors, a)
	}
	add(sortAct, actCtors...)
	add(sortLabel, "(|label| (|target| "+sortM+") (|action| "+sortAct+") (|count| Int))")
	for _, m := range s.machines() {
		if s.receives(m) {
			add(sym("W", m.Name), s.waits(m)...)
		}
	}
	// Tuples, options, boxes and seqs can number more of each other while declared: loop until none is new.
	for done, doneOpt, doneBox, doneSeq := 0, 0, 0, 0; done < len(s.tuples.list) || doneOpt < len(s.options.list) ||
		doneBox < len(s.boxes.list) || doneSeq < len(s.seqs.list); {
		for ; doneSeq < len(s.seqs.list); doneSeq++ {
			k := strconv.Itoa(doneSeq)
			e := s.seqs.list[doneSeq]
			s.ctors[bare(sym("mkQ", k))] = ctor{seq: true, sels: []string{sym("len", k), sym("arr", k)}}
			add(sym("Q", k), "("+sym("mkQ", k)+" ("+sym("len", k)+" Int) ("+sym("arr", k)+" "+s.arrOf(e, Pos{})+"))")
		}
		for ; doneBox < len(s.boxes.list); doneBox++ {
			k := strconv.Itoa(doneBox)
			s.ctors[bare(sym("box", k))] = ctor{some: true}
			add(sym("K", k), "("+sym("box", k)+" ("+sym("unbox", k)+" "+s.boxes.list[doneBox]+"))")
		}
		for ; done < len(s.tuples.list); done++ {
			t := s.tuples.list[done]
			k := strconv.Itoa(done)
			var fs, sels []string
			for i, e := range t.elems {
				sels = append(sels, sym("T", k, strconv.Itoa(i)))
				fs = append(fs, "("+sels[i]+" "+s.of(e, Pos{})+")")
			}
			s.ctors[bare(sym("mkT", k))] = ctor{tuple: t, sels: sels}
			add(sym("T", k), "("+strings.Join(append([]string{sym("mkT", k)}, fs...), " ")+")")
		}
		for ; doneOpt < len(s.options.list); doneOpt++ {
			k := strconv.Itoa(doneOpt)
			s.ctors[bare(sym("some", k))] = ctor{some: true, sels: []string{sym("val", k)}, is: sym("some", k)}
			s.ctors[bare(sym("none", k))] = ctor{none: true}
			add(sym("O", k), "("+sym("some", k)+" ("+sym("val", k)+" "+s.options.list[doneOpt]+"))", "("+sym("none", k)+")")
		}
	}
	if slices.Contains(s.used.list, sortNull) {
		s.ctors[bare(nullVal.text)] = ctor{val: NullV{}}
		add(sortNull, "("+nullVal.text+")")
	}
	if slices.Contains(s.used.list, sortAny) {
		cs := []string{"(" + anyNull.text + ")"}
		s.ctors[bare(anyNull.text)] = ctor{none: true}
		for k, t := range s.anys.list {
			n := strconv.Itoa(k)
			s.ctors[bare(sym("any", n))] = ctor{some: true, sels: []string{sym("unany", n)}, is: sym("any", n)}
			cs = append(cs, "("+sym("any", n)+" ("+sym("unany", n)+" "+s.of(t, Pos{})+"))")
		}
		add(sortAny, cs...)
	}
	out = append(out, "(declare-datatypes ("+strings.Join(names, " ")+") ("+strings.Join(bodies, " ")+"))")
	if len(kinds) > 0 {
		out = append(out, "(declare-fun |kind| ("+sortM+") "+sortKind+")")
	}
	for _, p := range slices.Sorted(maps.Keys(s.params.idx)) {
		out = append(out, "(declare-const "+sym("param", p)+" "+s.params.list[s.params.idx[p]]+")")
	}
	for _, a := range s.awaited.list {
		out = append(out, s.awaits(a))
	}
	for k, f := range s.keyFns.list {
		out = append(out, "(declare-fun "+sym("keys", strconv.Itoa(k))+" ("+f[0]+") (Seq "+f[1]+"))")
	}
	noEvent, unsent := sym("default", "Label"), label(nullM, con("ev", haltEvent), atom("1")).String()
	if finite { // neither a message, as none goes to null, nor an event's name, whose count is 0
		out = append(out, "(define-fun "+noEvent+" () "+sortLabel+" "+unsent+")")
	} else {
		out = append(out, "(declare-const "+noEvent+" "+sortLabel+")")
	}
	for _, f := range slices.Sorted(slices.Values(s.foreign.list)) {
		if !finite {
			out = append(out, "(declare-const "+sym("default", "F", f)+" "+sym("F", f)+")")
		}
	}
	for _, n := range s.seqOfs.list {
		k, _ := strconv.Atoi(n)
		out = append(out, "(declare-fun "+sym("seqof", n)+" ((Seq "+s.of(s.seqs.list[k], Pos{})+")) "+sym("Q", n)+")")
	}
	for k, e := range s.empties.list {
		a, j, z := con("empty", strconv.Itoa(k)), boundVar("j"), s.zero(e, Pos{})
		is := quantPat([]term{j}, []string{sortInt}, eq(sel(a, j), z), sel(a, j))
		if finite && !hasDefault(z, true) {
			z = atom(strings.ReplaceAll(z.String(), noEvent, unsent)) // cvc5 takes no defined name there
			is = eq(a, app("(as const "+s.arrOf(e, Pos{})+")", z))    // a value: no quantifier for the solver to give up on
		}
		out = append(out, "(declare-const "+a.text+" "+s.arrOf(e, Pos{})+")", "(assert "+is.String()+")")
	}
	out = append(out, s.castDefs...) // after the defaults they use
	return slices.Concat(out, pures, assertAll(axioms))
}

// searchTuning is what a search needs of the solver. With a foreign type, finite model finding too: without it, cvc5 may give a model
// that breaks a quantifier at a value of the type that only a tuple or option holds, and can't read the values it prints, as replays ask.
func (s *sorts) searchTuning(mbqi bool) []string {
	opts := smt.SearchTuning(mbqi)
	if len(s.foreign.list) > 0 {
		opts = append(opts, smt.FiniteTuning()...)
	}
	return opts
}

// assertAll are the commands asserting ts.
func assertAll(ts []term) []string {
	out := make([]string, len(ts))
	for i, t := range ts {
		out[i] = "(assert " + t.String() + ")"
	}
	return out
}

// bare is a symbol without the bars that quote it.
func bare(sym string) string { return strings.Trim(sym, "|") }

// targetOf is label l's target machine.
func targetOf(l term) term { return app("|target|", l) }

// label is the label of act sent to machine to, numbered count.
func label(to, act, count term) term { return app("|label|", to, act, count) }

// gotoAct is the action of a goto into state st of machine m, with arg (nil: none) for its entry.
func gotoAct(m *MachineDecl, st *StateDecl, arg term) term {
	if arg == nil {
		return con("go", m.Name, st.Name)
	}
	return app(sym("go", m.Name, st.Name), arg)
}

// plus is a + n, folded when a is a literal.
func plus(a term, n int) term {
	if k, ok := litInt(a); ok {
		return intLit(int64(k + n))
	}
	return app("+", a, intLit(int64(n)))
}

// less is a < b, folded when both are literals; sameInt is a = b likewise.
func less(a, b term) term {
	if x, ok := litInt(a); ok {
		if y, ok := litInt(b); ok {
			return boolLit(x < y)
		}
	}
	return app("<", a, b)
}

func sameInt(a, b term) term {
	if x, ok := litInt(a); ok {
		if y, ok := litInt(b); ok {
			return boolLit(x == y)
		}
	}
	return eq(a, b)
}

func boolLit(b bool) term {
	if b {
		return smtTrue
	}
	return smtFalse
}

// inRange says 0 <= i < n.
func inRange(i, n term) term { return and(app("<=", intLit(0), i), app("<", i, n)) }

// litInt is t's value when t is a non-negative integer literal.
func litInt(t term) (int, bool) {
	if t.kind != atomNode {
		return 0, false
	}
	k, err := strconv.Atoi(t.text)
	return k, err == nil
}

// kindNull is the null machine's kind.
const kindNull = "#null" // no P identifier has #

// nullKind says that the null machine is none of the machines, as P's null is.
func (s *sorts) nullKind() []term {
	if len(s.machines()) == 0 {
		return nil
	}
	return []term{kindIsNull(nullM)}
}

// kindIs is "r is a machine of kind m".
func kindIs(r term, m *MachineDecl) term {
	return eq(app("|kind|", r), con("k", m.Name))
}

func kindIsNull(r term) term { return eq(app("|kind|", r), con("k", kindNull)) }

// typed says x, a value of type t, is one a program can hold: a seq well formed, a Node a Node or null (P's typing
// allows null, so a quantifier binder's kind guard is stricter), in tuples too. True when t has neither. An event is no
// message if the program holds x; in a proof it may be one.
func (s *sorts) typed(t *ty, x term, held bool, pos Pos) term {
	switch t.kind {
	case kEvent:
		if held && t.name == "" {
			return s.noMessage(x, pos)
		}
	case kSeq:
		return s.wellFormed(t, x, pos)
	case kPerm:
		if m := s.prog.MachineByID[t.name]; m != nil && !m.Spec {
			return or(kindIs(x, m), eq(x, nullM)) // null itself: other references of its kind are none a program holds
		}
	case kTuple, kNamed:
		out := make([]term, len(t.elems))
		for i, e := range t.elems {
			out[i] = s.typed(e, s.field(t, i, x, pos), held, pos)
		}
		return and(out...)
	default: // its sort says it all
	}
	return smtTrue
}

// actionOf and countOf are label l's action and count.
func actionOf(l term) term { return app("|action|", l) }
func countOf(l term) term  { return app("|count|", l) }

func isEvent(label term, ev string) term {
	return app("(_ is "+sym("ev", ev)+")", actionOf(label))
}

func isGoto(label term, m *MachineDecl, st *StateDecl) term {
	return app("(_ is "+sym("go", m.Name, st.Name)+")", actionOf(label))
}

func and(xs ...term) term {
	if slices.Contains(xs, smtTrue) {
		xs = slices.DeleteFunc(slices.Clone(xs), func(x term) bool { return x == smtTrue })
	}
	switch len(xs) {
	case 0:
		return smtTrue
	case 1:
		return xs[0]
	}
	return app("and", xs...)
}

// conjuncts are the terms t is the conjunction of.
func conjuncts(t term) []term {
	if t.kind != appNode || t.text != "and" {
		return []term{t}
	}
	var out []term
	for _, x := range t.args {
		out = append(out, conjuncts(x)...)
	}
	return out
}

func or(xs ...term) term {
	switch len(xs) {
	case 0:
		return smtFalse
	case 1:
		return xs[0]
	}
	return app("or", xs...)
}

func implies(a, b term) term {
	if a == smtTrue || b == smtTrue {
		return b
	}
	return app("=>", a, b)
}

func not(x term) term   { return app("not", x) }
func eq(a, b term) term { return app("=", a, b) }
func ite(c, a, b term) term {
	switch {
	case a == b, c == smtTrue:
		return a
	case c == smtFalse:
		return b
	}
	return app("ite", c, a, b)
}

// fSelect reads an SMT array.
const fSelect = "select"

func sel(arr, k term) term { return app(fSelect, arr, k) }

func store(arr, k, v term) term {
	if v.kind == appNode && v.text == fSelect && v.args[0] == arr && v.args[1] == k { // arr unchanged
		return arr
	}
	return app("store", arr, k, v)
}

// forall is the formula body for every v of sort.
func forall(v term, sort string, body term) term {
	return quant("forall", []term{v}, []string{sort}, body)
}

func intLit(n int64) term {
	if n < 0 {
		return app("-", atom(strconv.FormatInt(-n, 10)))
	}
	return atom(strconv.FormatInt(n, 10))
}

// The SMT seq operations on a collection's keys (keysFn): element i, length and membership.
func nth(s, i term) term    { return app("seq.nth", s, i) }
func seqLen(s term) term    { return app("seq.len", s) }
func seqHas(s, v term) term { return app("seq.contains", s, app("seq.unit", v)) }
