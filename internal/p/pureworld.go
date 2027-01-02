package p

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/pogo-p/pogo/internal/smt"
)

// Pure functions without a body in a finite world: the solver lists every table of their values over the
// world's machines that the init conditions reading only pure functions allow, and each table is a world of its own.
// pogo check runs them concretely; pogo verify keeps them uninterpreted.

// maxSymmetryPerms bounds the renamings blocked per table; past it every renaming is listed.
const maxSymmetryPerms = 5040

// maxRenamedApps bounds those renamings' applications: past it too every renaming is listed.
const maxRenamedApps = 1 << 20

// maxPureArgs bounds the arguments of a pure function a finite world gives values.
const maxPureArgs = 4

// A finite world of n machines has 2^n sets of them, so these bound it.
const (
	maxSetWorld = 10      // machines, where a pure function takes a set
	maxPureApps = 1 << 16 // a pure function's applications
	maxSetBits  = 18      // log2 of the values nested quantifiers over sets take: at worst 40 s and 3 GB
)

// argKind is what an argument's code in a pureKey stands for.
type argKind uint8

const (
	argPlain   argKind = iota // an int, or a bool as 0 or 1
	argMachine                // a machine's index in the world
	argSet                    // a set of machines: the bits of their indexes
)

// pureApp is one application of a pure function without a body to arguments from the world.
type pureApp struct {
	key  pureKey
	args []argKind
	t    term
}

// pureKey is an application by function and its arguments' codes.
type pureKey struct {
	name string
	a    [maxPureArgs]int32
}

// pureWorlds are the tables of a finite world's pure functions without a body: per table, each application's value.
type pureWorlds struct {
	apps   []pureApp
	index  map[pureKey]int // application -> its index in apps
	texts  []string        // the applications as the solver reads them
	tables [][]Value
	capped bool   // stopped at the cap: more tables exist
	nulls  string // an init condition keeping null out of a pure's set, which a table has it in; "" if none does
	lo, hi int    // ints range over lo..hi
	ints   bool   // some pure takes or gives an int
	limit  *intLimit
	kinds  []*MachineDecl
	first  int           // machine j's ID is j+first
	n      int           // which of the check's worlds
	swaps  func() []bool // findSwaps, once
}

// newPureWorlds are apps' tables in the world of kinds, none yet.
func (v *verifier) newPureWorlds(apps []pureApp, kinds []*MachineDecl, ints IntRange, first int) *pureWorlds {
	pw := &pureWorlds{apps: apps, index: map[pureKey]int{}, texts: make([]string, len(apps)), lo: ints.Lo, hi: ints.Hi,
		kinds: kinds, first: first}
	for i, a := range apps {
		pw.index[a.key], pw.texts[i] = i, a.t.String()
	}
	for _, d := range v.prog.bodyless() {
		r := v.s.ty(d.Ret)
		pw.ints = pw.ints || r.kind == kInt || r.kind == kSet && r.elem.kind == kInt ||
			slices.ContainsFunc(d.Params, func(p Param) bool { return v.s.ty(p.Type).kind == kInt })
	}
	return pw
}

// read adds the table of s's model's values, and gives the model's values.
func (pw *pureWorlds) read(s *smt.Solver, p printer) ([]smt.Sexp, error) {
	vals, err := s.Values(pw.texts)
	if err != nil {
		return nil, err
	}
	table := make([]Value, len(vals))
	for i, val := range vals {
		table[i] = Copy(p.value(val)) // shared by every run that reads the table
	}
	pw.tables = append(pw.tables, table)
	return vals, nil
}

// IntRange is the ints that pure functions without a body take and give in a finite world; zero: 0..N-1.
type IntRange struct{ Lo, Hi int }

func (r IntRange) String() string {
	if r == (IntRange{}) {
		return ""
	}
	return fmt.Sprintf("%d..%d", r.Lo, r.Hi)
}

func (r IntRange) Type() string { return "lo..hi" }

func (r *IntRange) Set(v string) error {
	if v == "" {
		*r = IntRange{}
		return nil
	}
	lo, hi, ok := strings.Cut(v, "..")
	l, err1 := strconv.Atoi(strings.TrimSpace(lo))
	h, err2 := strconv.Atoi(strings.TrimSpace(hi))
	if !ok || err1 != nil || err2 != nil || l > h {
		return fmt.Errorf("want lo..hi with lo <= hi, not %q", v)
	}
	*r = IntRange{l, h}
	return nil
}

func (r IntRange) MarshalText() ([]byte, error)  { return []byte(r.String()), nil }
func (r *IntRange) UnmarshalText(b []byte) error { return r.Set(string(b)) }

// value is pure function name at args in table t; false outside the world (null, another machine, an int out of
// range).
func (pw *pureWorlds) value(t int, name string, args []Value) (Value, bool) {
	k := pureKey{name: name}
	if len(args) > maxPureArgs {
		return nil, false
	}
	for i, a := range args {
		switch a := a.(type) {
		case MachineV:
			j, ok := pw.machine(a)
			if !ok {
				return nil, false
			}
			k.a[i] = j
		case *SetV:
			for _, e := range a.Elems() {
				j, ok := pw.machine(e)
				if !ok {
					return nil, false
				}
				k.a[i] |= 1 << j
			}
		case IntV:
			if a < IntV(pw.lo) || a > IntV(pw.hi) {
				return nil, false
			}
			k.a[i] = int32(a) //nolint:gosec // within lo..hi
		case BoolV:
			if a {
				k.a[i] = 1
			}
		default:
			return nil, false
		}
	}
	i, ok := pw.index[k]
	if !ok {
		return nil, false
	}
	return pw.tables[t][i], true
}

// machine is v's index in the world; false for what isn't one of its machines.
func (pw *pureWorlds) machine(v Value) (int32, bool) {
	m, ok := v.(MachineV)
	j := m.ID - pw.first
	return int32(j), ok && j >= 0 && j < len(pw.kinds) //nolint:gosec // a world's machine index
}

// bodyless are the program's pure functions without a body, by name.
func (prog *Program) bodyless() []*PureDecl {
	var out []*PureDecl
	for _, n := range slices.Sorted(maps.Keys(prog.Proofs.Pures)) {
		if d := prog.Proofs.Pures[n]; d.Body == nil {
			out = append(out, d)
		}
	}
	return out
}

// readsState says whether e reads anything but pure functions and the world's kinds, itself or through a pure
// function's body: machine or spec variables, states, events, test params.
func (prog *Program) readsState(e Expr) bool {
	reads := false
	inspectPure(e, func(e Expr) {
		id, isID := e.(*IdentExpr)
		reads = reads || readsOthers(e) || isID && (id.Kind == MachineVar || id.Kind == GlobalParam)
	})
	return reads
}

// readsOthers says whether e itself reads what only proofs can: another machine's or a spec's variables or state, or
// an event label.
func readsOthers(e Expr) bool {
	switch e := e.(type) {
	case *FieldExpr:
		return e.Machine != nil || e.Spec != nil || e.Event != ""
	case *TestExpr:
		return e.Machine == nil
	case *TargetsExpr, *FlyingExpr, *StartedExpr, *WaitingExpr, *BeforeExpr, *TakeableExpr:
		return true
	case *IdentExpr:
		return e.Kind == SpecRef
	}
	return false
}

// readsNow says whether e itself reads what a step can change.
func readsNow(e Expr) bool {
	switch e := e.(type) {
	case *FieldExpr:
		return e.Machine != nil || e.Spec != nil
	case *TestExpr:
		return e.StateOf != nil
	case *FlyingExpr, *StartedExpr, *WaitingExpr, *BeforeExpr, *TakeableExpr:
		return true
	}
	return false
}

// inspectPure calls f on e and every expression inside it, and inside the body of each pure function they call.
func inspectPure(e Expr, f func(Expr)) {
	seen := map[*PureDecl]bool{}
	var walk func(Expr)
	walk = func(e Expr) {
		inspect(e, func(e Expr) {
			f(e)
			if c, ok := e.(*CallExpr); ok && c.Pure != nil && c.Pure.Body != nil && !seen[c.Pure] {
				seen[c.Pure] = true
				walk(c.Pure.Body)
			}
		})
	}
	walk(e)
}

// verifyOnly is the first expression in e, or in a pure function's body it calls, that pogo check can't evaluate as
// code: a proof expression, or what may choose, wait or change state (a call to a function, new, $, choose); nil if
// none. The rest is code over the arguments, which the interpreter and verify's expansion read alike.
func verifyOnly(e Expr) (out Expr) {
	inspectPure(e, func(e Expr) {
		if out != nil {
			return
		}
		switch x := e.(type) {
		case *QuantExpr, *NewExpr, *NondetExpr:
			out = e
		case *CallExpr:
			if x.Fun != nil || x.Name == builtinChoose && x.Pure == nil {
				out = e
			}
		default:
			if readsOthers(e) {
				out = e
			}
		}
	})
	return out
}

// codeCallsBodyless says whether code calls a pure function without a body, itself or through a pure function's body.
func (prog *Program) codeCallsBodyless() bool {
	for d := range prog.codePures {
		if d.Body == nil || callsBodyless(d.Body) {
			return true
		}
	}
	return false
}

// callsBodyless says whether e calls a pure function without a body, itself or through a pure function's body.
func callsBodyless(e Expr) bool { return bodylessCalls(e) != nil }

// bodylessCalls are the pure functions without a body e calls, itself or through a pure function's body, as symbols.
func bodylessCalls(e Expr) []string {
	var out []string
	inspectPure(e, func(e Expr) {
		if c, ok := e.(*CallExpr); ok && c.Pure != nil && c.Pure.Body == nil && !slices.Contains(out, sym("pure", c.Name)) {
			out = append(out, sym("pure", c.Name))
		}
	})
	return out
}

// stateless is an init condition that reads no state: it holds in every state, but P assumes it only at the start.
type stateless struct {
	at    Pos
	pures []string // bodylessCalls
}

// statelessInits are the init conditions that read no state and call a pure function without a body.
func (prog *Program) statelessInits() []stateless {
	var out []stateless
	for _, e := range prog.Proofs.Inits {
		if pures := prog.statelessPures(e); pures != nil {
			out = append(out, stateless{e.pos(), pures})
		}
	}
	return out
}

// statelessPures are e's bodylessCalls if e reads no state.
func (prog *Program) statelessPures(e Expr) []string {
	if prog.readsState(e) {
		return nil
	}
	return bodylessCalls(e)
}

// pureApps are every application of the pure functions without a body to the world's machines (not null: values
// there tell no run apart, as a run sending to null fails), bools, and ints in lo..hi.
func (v *verifier) pureApps(kinds []*MachineDecl, lo, hi int, intSets bool) ([]pureApp, error) {
	var out []pureApp
	for _, d := range v.prog.bodyless() {
		if r := v.s.ty(d.Ret); !v.concreteRet(r, intSets) {
			return nil, errAt(d.Pos, "pure %s gives a %s: a finite world's pure functions without a body give machines, sets of them, bools, enums, ints or (in check) sets of ints", d.Name, r)
		}
		if len(d.Params) > maxPureArgs {
			return nil, errAt(d.Pos, "pure %s takes %d arguments: a finite world's pure functions without a body take at most %d", d.Name, len(d.Params), maxPureArgs)
		}
		type arg struct {
			t    term
			code int32
		}
		doms, argKinds, total := make([][]arg, len(d.Params)), make([]argKind, len(d.Params)), 1
		for i, p := range d.Params {
			t := v.s.ty(p.Type)
			switch {
			case v.isMachine(t):
				argKinds[i] = argMachine
				for j, m := range kinds {
					if isOf(m, t) {
						doms[i] = append(doms[i], arg{mref(j), int32(j)}) //nolint:gosec // a machine index
					}
				}
			case t.kind == kSet && v.isMachine(t.elem):
				argKinds[i] = argSet
				if len(kinds) > maxSetWorld {
					return nil, errAt(d.Pos, "pure %s takes a %s, and %d machines have 2^%d: pogo lists them for at most %d machines",
						d.Name, t, len(kinds), len(kinds), maxSetWorld)
				}
				others := 0 // machines a set of this type can't hold
				for j, m := range kinds {
					if !isOf(m, t.elem) {
						others |= 1 << j
					}
				}
				for bits := range 1 << len(kinds) {
					if bits&others == 0 {
						doms[i] = append(doms[i], arg{subset(bits), int32(bits)}) //nolint:gosec // at most maxSetWorld bits
					}
				}
			case t.kind == kBool:
				doms[i] = []arg{{smtFalse, 0}, {smtTrue, 1}}
			case t.kind == kInt:
				for n := lo; n <= hi; n++ {
					doms[i] = append(doms[i], arg{intLit(int64(n)), int32(n)}) //nolint:gosec // a small int
				}
			default:
				return nil, errAt(d.Pos, "pure %s takes a %s: a finite world's pure functions without a body take machines, sets of them, bools or ints", d.Name, t)
			}
			if len(doms[i]) == 0 {
				doms = nil // no machine of the kind: no application
				break
			}
			if total *= len(doms[i]); total > maxPureApps {
				return nil, errAt(d.Pos, "pure %s has more than %d applications in a world of %d machines: create fewer machines",
					d.Name, maxPureApps, len(kinds))
			}
		}
		if doms == nil {
			continue
		}
		for _, at := range product(doms, maxPureApps) {
			a := pureApp{key: pureKey{name: d.Name}, args: argKinds}
			args := make([]term, len(at))
			for i, x := range at {
				args[i], a.key.a[i] = x.t, x.code
			}
			a.t = v.pureTerm(d, args)
			out = append(out, a)
		}
	}
	return out, nil
}

// spellable is an error when an init condition or axiom nests too many quantifiers over sets of machines for a world
// of n.
func (v *verifier) spellable(n int) error {
	for _, e := range slices.Concat(v.prog.Proofs.Axioms, v.prog.Proofs.Inits) {
		if sets := v.setsBound(e, nil); sets*(n+1) > maxSetBits {
			return errAt(e.pos(), "%d nested quantifiers over sets of machines take 2^%d values in a world of %d machines and null, and pogo lists at most 2^%d: create fewer machines",
				sets, sets*(n+1), n, maxSetBits)
		}
	}
	return nil
}

// setsBound is the most sets of machines that quantifiers nested in e bind at once, in the bodies of the pure functions
// it calls too, but those of in, being expanded.
func (v *verifier) setsBound(e Expr, in []*PureDecl) int {
	own, nested := 0, 0
	switch e := e.(type) {
	case *QuantExpr:
		for _, b := range e.Bound {
			if v.s.of(v.s.ty(b.Type), e.Pos) == sortMs {
				own++
			}
		}
	case *CallExpr:
		if d := e.Pure; d != nil && d.Body != nil && !slices.Contains(in, d) {
			nested = v.setsBound(d.Body, append(slices.Clone(in), d))
		}
	}
	inspect1(e, func(Expr) {}, func(x Expr) { nested = max(nested, v.setsBound(x, in)) })
	return own + nested
}

// concreteRet says a world's table can hold a pure's value of type t; intSets allows sets of ints in lo..hi.
func (v *verifier) concreteRet(t *ty, intSets bool) bool {
	switch t.kind {
	case kBool, kInt, kEnum, kMachine, kPerm:
		return true
	case kSet:
		return v.isMachine(t.elem) || intSets && t.elem.kind == kInt
	default:
		return false
	}
}

// isMachine says t is machine or a machine kind, not an interface.
func (v *verifier) isMachine(t *ty) bool {
	return t.kind == kMachine || t.kind == kPerm && v.prog.MachineByID[t.name] != nil
}

// isOf says a machine of kind m has machine type t.
func isOf(m *MachineDecl, t *ty) bool { return t.kind == kMachine || m.Name == t.name }

// spelled says a pure function's argument of this sort, a set of machines in a finite world, is given as whether each
// machine, then null, is in it: without arrays to tell apart, the solver lists far more sets.
func (v *verifier) spelled(sort string) bool { return v.finite > 0 && sort == sortMs }

// pureTerm is pure function d applied to args, as the verifier names it.
func (v *verifier) pureTerm(d *PureDecl, args []term) term {
	given := v.given(d, args)
	applied := func(f string) term {
		if len(given) == 0 {
			return atom(f)
		}
		return app(f, given...)
	}
	if ms := v.retMembers(d); ms != nil {
		set := v.s.zero(v.s.ty(d.Ret), d.Pos)
		for k, m := range ms {
			set = store(set, m, applied(sym("pure", d.Name, strconv.Itoa(k))))
		}
		return set
	}
	return applied(sym("pure", d.Name))
}

// retMembers are the machines d's set of machines may hold, when v spells it as a Bool function per member (cvc5
// struggles with many arrays an uninterpreted function gives); nil otherwise.
func (v *verifier) retMembers(d *PureDecl) []term {
	if !v.members || v.kinds == nil {
		return nil
	}
	r := v.s.ty(d.Ret)
	if r.kind != kSet || !v.isMachine(r.elem) {
		return nil
	}
	var out []term
	for j, m := range v.kinds {
		if isOf(m, r.elem) {
			out = append(out, mref(j))
		}
	}
	return append(out, nullM)
}

// given are args as d's application takes them: a set of machines spelled as whether each machine, then null, is in.
func (v *verifier) given(d *PureDecl, args []term) []term {
	var given []term
	for i, a := range args {
		if !v.spelled(v.s.of(v.s.ty(d.Params[i].Type), d.Pos)) {
			given = append(given, a)
			continue
		}
		for _, r := range v.domain(sortM) {
			given = append(given, v.folded(sel(a, r)))
		}
	}
	return given
}

// enumeratePures lists the tables of prog's pure functions without a body in the world of kinds that the init
// conditions reading only pure functions allow: one per renaming class of groups (machine indexes nothing tells
// apart), at most most (0: any number). Machine j has ID j+first. As in pogo verify, machine ranges over null too.
func (prog *Program) enumeratePures(ctx context.Context, bin string, kinds []*MachineDecl, ints IntRange, groups [][]int,
	first, most int) (pw *pureWorlds, err error) {
	defer catch(&err)
	v := (&verifier{prog: prog, s: newSorts(prog), keys: finiteKeys, capped: new(atomic.Bool), members: true}).among(kinds)
	if ints == (IntRange{}) {
		ints.Hi = max(len(kinds)-1, 0) // 0..0 in a world of no machines
	}
	apps, err := v.pureApps(kinds, ints.Lo, ints.Hi, true)
	if err == nil {
		err = v.spellable(len(kinds))
	}
	if err != nil {
		return nil, err
	}
	pw = v.newPureWorlds(apps, kinds, ints, first)
	pw.limit, pw.swaps = prog.newIntLimit(ints), sync.OnceValue(pw.findSwaps)
	v.limit = pw.limit
	q := &query{name: "pure worlds", world: kindNames(kinds)}
	for _, a := range apps {
		d := prog.Proofs.Pures[a.key.name]
		switch r := v.s.ty(d.Ret); {
		case r.kind == kInt:
			q.assume(app("<=", intLit(int64(ints.Lo)), a.t))
			q.assume(app("<=", a.t, intLit(int64(ints.Hi))))
		case r.kind == kSet && r.elem.kind == kInt: // a subset of lo..hi, spelled out: no quantifier
			set := v.s.zero(r, d.Pos)
			for n := ints.Lo; n <= ints.Hi; n++ {
				set = store(set, intLit(int64(n)), q.fresh("Bool", "has"))
			}
			q.assume(eq(a.t, set))
		}
	}
	g := v.fresh(q)
	var conds []string
	for _, e := range slices.Concat(prog.Proofs.Axioms, prog.Proofs.Inits) {
		if prog.readsState(e) {
			continue
		}
		for _, f := range conjuncts(v.holds(q, g, e)) { // one at a time: spelled out, e may be far larger than a term may be
			if f != smtTrue {
				conds = append(conds, q.assert(f, e.pos()))
			}
		}
	}
	s, err := smt.Start(ctx, bin)
	if err != nil {
		return nil, err
	}
	defer func() { _ = s.Close() }()
	conds = slices.Concat(q.between(mark{}, q.mark()), conds)
	pures, typing := v.pureDefs()
	sets := setsIn(slices.Concat(assertAll(typing), conds)) // not all: 30 machines have 2^31
	// short names for the applications: the solver repeats each with its value
	defs := make([]string, len(apps))
	for i, a := range apps {
		d, name := prog.Proofs.Pures[a.key.name], sym("app", strconv.Itoa(i))
		defs[i] = "(define-fun " + name + " () " + v.s.of(v.s.ty(d.Ret), d.Pos) + " " + pw.texts[i] + ")"
		pw.texts[i] = name
	}
	if err := s.Do(slices.Concat(smt.Tuning(), v.s.searchTuning(true), []string{setLogic}, v.preludeOf(kinds, sets, pures, typing), conds, defs)...); err != nil {
		return nil, err
	}
	perms := renamings(groups, len(kinds))
	if len(perms)*len(apps) > maxRenamedApps {
		perms = perms[:1]
	}
	appPerm := make([][]int, len(perms)) // per renaming, where it takes each application
	for p, perm := range perms {
		appPerm[p] = make([]int, len(apps))
		for i, a := range apps {
			appPerm[p][i] = pw.index[renamedKey(a, perm)]
		}
	}
	atoms := map[string]int{} // the world's machines as the solver prints them
	for j := range kinds {
		atoms[bare(mref(j).String())] = j
	}
	p := v.s.printer(kinds, first)
	named := map[term]term{} // an application's equality with a value, in many blocks, -> its name
	for {
		res, err := s.Check()
		if err != nil {
			return nil, err
		}
		if res == smt.Unsat {
			return pw, nil
		}
		if most > 0 && len(pw.tables) == most {
			pw.capped = true
			return pw, nil
		}
		if res != smt.Sat {
			return nil, fmt.Errorf("the solver gave up listing the pure functions' values in a world of %s, after %d", kindNames(kinds), len(pw.tables))
		}
		if len(apps) == 0 { // nothing tells worlds apart: one
			pw.tables = append(pw.tables, nil)
			return pw, nil
		}
		vals, err := pw.read(s, p)
		if err != nil {
			return nil, err
		}
		for i, val := range pw.tables[len(pw.tables)-1] {
			if pw.nulls != "" {
				break
			}
			if set, ok := val.(*SetV); ok && set.Has(Null) {
				pw.nulls = v.nullFreePure(prog.Proofs.Pures[apps[i].key.name])
			}
		}
		var names []string
		blocks := map[string]bool{}
		for k, perm := range perms {
			same := make([]term, len(apps))
			for i := range apps {
				j := appPerm[k][i]
				is := v.sameAs(apps[j].t, renamedVal(vals[i], perm, atoms), nil)
				if named[is] == nil {
					named[is] = con("is", strconv.Itoa(len(named)))
					names = append(names, "(define-fun "+named[is].String()+" () Bool "+is.String()+")")
				}
				same[j] = named[is]
			}
			blocks["(assert "+not(and(same...)).String()+")"] = true
		}
		if err := s.Do(slices.Concat(names, slices.Sorted(maps.Keys(blocks)))...); err != nil {
			return nil, err
		}
	}
}

// nullFreePure is the init condition keeping null out of d's sets: quantifiers over a machine kind skip null, so a
// condition on members alone leaves it free in each set, doubling the tables per application.
func (v *verifier) nullFreePure(d *PureDecl) string {
	binds, args := make([]string, len(d.Params)), make([]string, len(d.Params))
	for i, p := range d.Params {
		binds[i], args[i] = p.Name+": "+v.s.ty(p.Type).String(), p.Name
	}
	e := fmt.Sprintf("!(default(%s) in %s(%s))", v.s.ty(d.Ret).elem, d.Name, strings.Join(args, ", "))
	if len(binds) > 0 {
		e = "forall (" + strings.Join(binds, ", ") + ") :: " + e
	}
	return "init-condition " + e
}

// nullHint names the init condition nulls when a cut listing's tables differ in null; "" without one.
func nullHint(nulls string) string {
	if nulls == "" {
		return ""
	}
	return "; tables differ in null: if a set never holds it, add " + nulls
}

// renamings are the permutations of n machine indexes that permute within each group, the identity first; past
// maxSymmetryPerms only the identity.
func renamings(groups [][]int, n int) [][]int {
	id := make([]int, n)
	for i := range id {
		id[i] = i
	}
	out := [][]int{id}
	if (&symmetry{groups: groups}).gain() > maxSymmetryPerms {
		return out
	}
	for _, g := range groups {
		var next [][]int
		for _, base := range out {
			for _, order := range permutations(g) {
				p := slices.Clone(base)
				for i, j := range g {
					p[j] = order[i]
				}
				next = append(next, p)
			}
		}
		out = next
	}
	return out
}

// permutations are every ordering of xs, xs itself first.
func permutations(xs []int) [][]int {
	if len(xs) <= 1 {
		return [][]int{slices.Clone(xs)}
	}
	var out [][]int
	for i := range xs {
		rest := slices.Concat(xs[:i], xs[i+1:])
		for _, p := range permutations(rest) {
			out = append(out, append([]int{xs[i]}, p...))
		}
	}
	return out
}

// renamedKey is application a with its machines renamed by perm.
func renamedKey(a pureApp, perm []int) pureKey {
	k := a.key
	for i, kind := range a.args {
		switch kind {
		case argMachine:
			k.a[i] = int32(perm[k.a[i]]) //nolint:gosec // a machine index
		case argSet:
			var bits int32
			for j, to := range perm {
				bits |= k.a[i] >> j & 1 << to
			}
			k.a[i] = bits
		case argPlain:
		}
	}
	return k
}

// renamedVal is model value v with the world's machines (atoms, by index) renamed by perm.
func renamedVal(v smt.Sexp, perm []int, atoms map[string]int) smt.Sexp {
	if v.IsList {
		l := make([]smt.Sexp, len(v.List))
		for i, x := range v.List {
			l[i] = renamedVal(x, perm, atoms)
		}
		return smt.Sexp{IsList: true, List: l}
	}
	if j, ok := atoms[bare(v.Atom)]; ok {
		return smt.Sexp{Atom: mref(perm[j]).String()}
	}
	return v
}

// ref is machine j of the world.
func (pw *pureWorlds) ref(j int) MachineV { return MachineV{ID: j + pw.first, Name: pw.kinds[j].Name} }

// set is the set of the world's machines whose bits are set.
func (pw *pureWorlds) set(bits int) *SetV {
	s := &SetV{}
	for j := range pw.kinds {
		if bits>>j&1 != 0 {
			s.Add(pw.ref(j))
		}
	}
	return s
}

// args are a's arguments.
func (pw *pureWorlds) args(a pureApp) []Value {
	out := make([]Value, len(a.args), len(a.args)+2)
	for i, kind := range a.args {
		code := int(a.key.a[i])
		switch kind {
		case argMachine:
			out[i] = pw.ref(code)
		case argSet:
			out[i] = pw.set(code)
		case argPlain:
			out[i] = IntV(code)
		}
	}
	return out
}

// describe is table i as P calls: the true ones of bool functions, the values of the others.
func (pw *pureWorlds) describe(i int) string {
	var parts []string
	for k, a := range pw.apps {
		args := make([]string, len(a.args))
		for n, v := range pw.args(a) {
			args[n] = v.String()
		}
		call := a.key.name + "(" + strings.Join(args, ", ") + ")"
		switch v := pw.tables[i][k].(type) {
		case BoolV:
			if v {
				parts = append(parts, call)
			}
		default:
			parts = append(parts, call+" = "+v.String())
		}
	}
	return strings.Join(parts, ", ")
}

// ---- pogo check ----

// pureCheck is a check's worlds for pure functions without a body, shared by its runs: per world (the machines the
// test's main created in its start entry), the tables every init condition holds in.
type pureCheck struct {
	prog       *Program
	bin        string
	ints       IntRange
	max        int
	sorts      *sorts
	stateConds []stateCond
	mu         sync.Mutex
	worlds     map[string]*checkWorld
}

// stateCond is an axiom or init condition the solver can't check alone: it reads state or params.
type stateCond struct {
	what string // for messages
	e    Expr
}

// checkWorld is one world's tables and what became of them, listed once.
type checkWorld struct {
	n       int
	once    sync.Once
	pw      *pureWorlds
	keep    []int  // the tables every init condition holds in
	dropped string // an init condition false in a dropped table
	err     error
}

// newPureCheck is the check's worlds, or nil when code calls no pure function without a body.
func (prog *Program) newPureCheck(o Options) (*pureCheck, error) {
	if !prog.codeCallsBodyless() {
		return nil, nil
	}
	bin, _, err := smt.Find()
	if err != nil {
		return nil, fmt.Errorf("pure functions without a body need cvc5: %w", err)
	}
	pc := &pureCheck{prog: prog, bin: bin, ints: o.PureInts, max: o.Worlds, sorts: newSorts(prog), worlds: map[string]*checkWorld{}}
	pc.stateConds = prog.conditions(prog.readsState)
	return pc, prog.listable(pc.ints, pc.sorts)
}

// conditions are the axioms and init conditions keep takes.
func (prog *Program) conditions(keep func(Expr) bool) []stateCond {
	var out []stateCond
	add := func(what string, es []Expr) {
		for _, e := range es {
			if keep(e) {
				out = append(out, stateCond{what, e})
			}
		}
	}
	add("axiom", prog.Proofs.Axioms)
	add("init condition", prog.Proofs.Inits)
	return out
}

// firstBroken is why the first of cs that m's run breaks or can't evaluate does; "" when each holds.
func firstBroken(m *machine, cs []stateCond) string {
	for _, c := range cs {
		holds, err := evalProof(m, c.e)
		if err != "" {
			return fmt.Sprintf("%s: can't check this %s: %s", c.e.pos(), c.what, err)
		}
		if !holds {
			return fmt.Sprintf("%s: %s false", c.e.pos(), c.what)
		}
	}
	return ""
}

// fixWorld fixes the world of pure functions without a body when the test's main m ends its start entry: every
// other machine, which waited until now, and one table of values the init conditions allow, a choice the search
// branches on.
func (r *run) fixWorld(m *machine) {
	r.holder = nil
	dom := r.machines[1:]
	w := r.pures.world(r, dom)
	unbegun := func(internal bool, why string) {
		panic(&bugError{msg: fmt.Sprintf("%s: %s", m.decl.Pos, why), pos: m.decl.Pos, internal: internal, unbegun: true})
	}
	if w.err != nil {
		if r.ctx != nil && r.ctx.Err() != nil {
			panic(outOfTime{})
		}
		at, ok := errors.AsType[*Error](w.err)
		unbegun(ok && at.Internal, w.err.Error())
	}
	if len(w.keep) == 0 {
		var names []string
		for _, d := range r.prog.bodyless() {
			names = append(names, d.Name)
		}
		why := " values of " + strings.Join(names, ", ") + " on the machines main created (" + kindNames(w.pw.kinds) + ") satisfy the init conditions"
		if w.dropped != "" {
			why += "; " + w.dropped
		}
		if w.pw.capped { // the tables not listed may
			unbegun(false, fmt.Sprintf("none of the first %d%s%s: list more (check.worlds, 0 lists all)", len(w.pw.tables), why, nullHint(w.pw.nulls)))
		}
		unbegun(false, "no"+why+": the proof covers no such world")
	}
	r.world, r.table = w.pw, w.keep[m.pick(len(w.keep))]
	if r.tracing {
		r.log("pure functions without a body take table %d of %d: %s", r.table+1, len(w.pw.tables), w.pw.describe(r.table))
	}
}

// world is the tables for the world of dom as r has it, listed once per check.
func (pc *pureCheck) world(r *run, dom []*machine) *checkWorld {
	var sig []byte
	for _, d := range dom {
		sig = appendValue(appendString(sig, d.decl.Name), d.payload)
	}
	for _, mon := range r.monitors {
		sig = appendString(sig, mon.state.Name)
		mon.eachVar(func(v Value) { sig = appendValue(sig, v) })
	}
	alike := symmetric(r, dom)
	sig = appendValue(sig, BoolV(alike == nil)) // tables listed up to renaming don't do where main holds a machine
	pc.mu.Lock()
	w := pc.worlds[string(sig)]
	if w == nil {
		w = &checkWorld{n: len(pc.worlds)}
		pc.worlds[string(sig)] = w
	}
	pc.mu.Unlock()
	w.once.Do(func() { pc.list(r, dom, alike, w) })
	return w
}

// list fills in w, the world of dom, of which alike may change places: its tables, and those every init condition holds in.
func (pc *pureCheck) list(r *run, dom []*machine, alike [][]int, w *checkWorld) {
	defer func() { // listed once: later runs must see why this one failed, not a world half listed
		if rec := recover(); rec != nil {
			w.err = internalAt(Pos{}, "listing the values of pure functions without a body: %v", rec)
		}
	}()
	kinds := make([]*MachineDecl, len(dom))
	for j, d := range dom {
		kinds[j] = d.decl
	}
	ctx := r.ctx
	if ctx == nil {
		ctx = context.Background()
	}
	if w.pw, w.err = pc.prog.enumeratePures(ctx, pc.bin, kinds, pc.ints, alike, r.machines[0].id+1, pc.max); w.err != nil {
		return
	}
	w.pw.n = w.n
	// a replay run of the world, main first but outside quantifiers, reads each table in turn
	t := 0
	rp := &replaying{ty: pc.sorts.ty, limit: w.pw.limit,
		lookup: func(name string, args []Value) (Value, bool) { return w.pw.value(t, name, args) }}
	ev := rp.newRun(pc.prog, r.test.Params)
	ev.base = 1
	ev.create(r.machines[0].decl, Null)
	for _, d := range dom {
		m := ev.create(d.decl, d.payload)
		m.state, m.vars = d.decl.Start, d.vars
	}
	for _, mon := range r.monitors {
		ev.monitor(mon.decl)
		c := ev.monitors[len(ev.monitors)-1]
		c.state, c.vars = mon.state, mon.vars
	}
	for _, d := range pc.prog.Machines { // an init condition may read a spec the test doesn't assert: as it starts
		if d.Spec && !slices.ContainsFunc(r.monitors, func(m *machine) bool { return m.decl == d }) {
			ev.monitor(d)
			ev.monitors[len(ev.monitors)-1].state = d.Start
		}
	}
	for t = range w.pw.tables {
		if why := firstBroken(ev.machines[0], pc.stateConds); why != "" {
			w.dropped = cmp.Or(w.dropped, why)
			continue
		}
		w.keep = append(w.keep, t)
	}
}

// symmetric are the machines of dom nothing tells apart (same kind and payload), by index; none when main, a
// payload, a message or a monitor holds a machine, or main sent them anything.
func symmetric(r *run, dom []*machine) [][]int {
	if slices.ContainsFunc(r.machines[0].inbox, func(e event) bool { return holdsMachine(e.payload) }) {
		return nil
	}
	for _, m := range append([]*machine{r.machines[0]}, r.monitors...) {
		for _, v := range m.vars {
			if holdsMachine(v) {
				return nil
			}
		}
	}
	byKey := map[string][]int{}
	var order []string
	for j, d := range dom {
		if len(d.inbox) > 0 || holdsMachine(d.payload) {
			return nil
		}
		k := string(appendValue(appendString(nil, d.decl.Name), d.payload))
		if _, ok := byKey[k]; !ok {
			order = append(order, k)
		}
		byKey[k] = append(byKey[k], j)
	}
	var out [][]int
	for _, k := range order {
		if len(byKey[k]) > 1 {
			out = append(out, byKey[k])
		}
	}
	return out
}

// evalProof evaluates proof expression e in m's replay, or says why it can't.
func evalProof(m *machine, e Expr) (holds bool, why string) {
	defer func() {
		switch rec := recover().(type) {
		case nil:
		case proofOnly:
			why = string(rec)
		case replayStop:
			why = string(rec)
		case *bugError:
			why = rec.msg
		default:
			panic(rec)
		}
	}()
	return m.holds(e), ""
}

// worldPure is a pure function without a body at args, from the fixed world's table.
func (m *machine) worldPure(e *CallExpr, args []Value) Value {
	v, ok := m.r.world.value(m.r.table, e.Name, args)
	if !ok {
		m.fail(e.Pos, "pure %s gets %v: check gives pure functions without a body values only on the machines the test's main created in its start entry (not null or a machine created later) and ints %d..%d",
			e.Name, args, m.r.world.lo, m.r.world.hi)
	}
	return v
}

// PureWorlds is what a check gave pure functions without a body: worlds (machine sets main created) and their
// tables of values, those the init conditions dropped, the ints they ranged over, and whether a cap cut a listing.
type PureWorlds struct {
	Worlds  int    `json:"worlds"`
	Tables  int    `json:"tables"` // run: the init conditions hold in them
	Dropped int    `json:"dropped,omitempty"`
	Ints    string `json:"ints,omitempty"` // lo..hi, when a pure takes or gives an int, or a quantifier was limited to them
	Capped  bool   `json:"capped,omitempty"`
	Nulls   string `json:"nulls,omitempty"` // when capped: the init condition keeping null out of a set a table has it in
}

func (pw *PureWorlds) String() string {
	// says every table was run, so a disjunctive init condition doesn't read as left unenumerated
	s := "pure functions without a body: all " + plural(pw.Tables, "table") + " of their values the init conditions allow"
	if pw.Capped {
		s = "pure functions without a body: " + plural(pw.Tables, "table") + " of their values (check.worlds cut some sets' listing short, 0 lists all" + nullHint(pw.Nulls) + ")"
	}
	if pw.Dropped > 0 {
		s += fmt.Sprintf(" (%d more fail the init conditions)", pw.Dropped)
	}
	s += ", over " + plural(pw.Worlds, "set") + " of machines main created"
	if pw.Ints != "" {
		s += ", ints " + pw.Ints
	}
	return s
}

// summary is what the check's runs gave pure functions without a body; nil if they took none.
func (pc *pureCheck) summary() *PureWorlds {
	if pc == nil {
		return nil
	}
	pc.mu.Lock()
	defer pc.mu.Unlock()
	if len(pc.worlds) == 0 {
		return nil
	}
	out := &PureWorlds{Worlds: len(pc.worlds)}
	for _, w := range pc.worlds {
		if w.pw == nil {
			continue
		}
		out.Tables += len(w.keep)
		out.Dropped += len(w.pw.tables) - len(w.keep)
		out.Capped = out.Capped || w.pw.capped
		if w.pw.capped {
			out.Nulls = cmp.Or(out.Nulls, w.pw.nulls)
		}
		if w.pw.ints || w.pw.limit.used {
			out.Ints = fmt.Sprintf("%d..%d", w.pw.lo, w.pw.hi) // not String: 0..0 is a range here
		}
	}
	return out
}

// ---- verify's explicit search ----

// modelPures is s's model's table of the pure functions without a body over the search's world, ints in 0..N-1, with
// the model's values; nil when there are none, or a table can't hold one's types or every value (the run asks
// the model for each value it reads).
func (x *explorer) modelPures(s *smt.Solver, p printer) (*pureWorlds, []smt.Sexp, error) {
	if len(x.pures.apps) == 0 {
		return nil, nil, nil
	}
	pw := *x.pures
	pw.tables = nil
	vals, err := pw.read(s, p)
	if err != nil {
		return nil, nil, err
	}
	return &pw, vals, nil
}

// appendTable encodes which table of values r has, if it is fixed.
func (r *run) appendTable(b []byte) []byte {
	n := 0
	if r.world != nil {
		n = r.world.n + 1
	}
	return appendInt(appendInt(b, n), r.table)
}
