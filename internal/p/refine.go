package p

import (
	"context"
	"errors"
	"maps"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/pogo-p/pogo/internal/smt"
)

// Refining: cvc5 seldom finds models of init conditions quantified over unbounded sorts, so the explicit search
// couldn't start. It solves a relaxed world instead, without them, and checks each initial state the solver gives
// against them, with the state fixed: easy for the solver. Where a state breaks one, an instance of it, at the keys
// and values where it breaks, joins the relaxation, which excludes that state. Every initial state still satisfies
// the relaxation, so the search still enumerates them all.

// maxInstances bounds the instances refining adds to a world; maxBreaking those for one state.
const maxInstances, maxBreaking = 512, 16

// inst is an instance of init condition init, its bound variables at key constants or literals.
type inst struct {
	init int
	at   []instAt
}

// instAt is a bound variable's value in an instance: the world's key constant key, or with key < 0, literal lit.
type instAt struct {
	key int
	lit string
}

// quantified says init condition t, encoded in q's world, has a quantifier the world's machines don't expand.
func quantified(q *query, t term) bool {
	text := q.print(t, Pos{}) + strings.Join(q.defs, "")
	return strings.Contains(text, "(forall ") || strings.Contains(text, "(exists ")
}

// onAbstract says whether init condition e only limits the values of abstract types. A relaxed world keeps it, as it does
// axioms: fixing a state doesn't fix those values, so the solver couldn't check it there.
func (v *verifier) onAbstract(e Expr) bool {
	only := !v.prog.readsState(e) && !callsBodyless(e)
	inspectPure(e, func(e Expr) {
		if q, ok := e.(*QuantExpr); ok {
			only = only && !slices.ContainsFunc(q.Bound, func(b Param) bool { return v.s.ty(b.Type).kind != kForeign })
		}
	})
	return only
}

// instance is init condition in.init at its bindings, in state g.
func (u *unrolling) instance(g *globals, in inst) term {
	guards, core := u.instantiate(g, u.v.prog.Proofs.Inits[in.init], func(i int) term {
		if k := in.at[i].key; k >= 0 {
			return u.keys[k].t
		}
		return atom(in.at[i].lit)
	})
	return implies(and(guards...), core)
}

// refiner checks a relaxed world's initial states against the init conditions it skipped.
type refiner struct {
	u       *unrolling
	targets []target            // per skipped init condition, where it breaks
	paths   [][]map[string]bool // per skipped init condition, keyPaths
	skipped []term              // the conditions themselves
	added   int                 // instances added
	fixed   world               // the world without them: a fixed state needs none
	plain   bool                // cvc5 rejected a check with model-based instantiation: the rest go without
}

func newRefiner(w world) *refiner {
	u := w.u
	r := &refiner{u: u}
	var invs []*Invariant
	for _, i := range u.quantified {
		e := u.v.prog.Proofs.Inits[i]
		invs = append(invs, &Invariant{Name: "init", Body: e, Pos: e.pos()})
		r.paths = append(r.paths, keyPaths(e))
		r.skipped = append(r.skipped, u.v.holds(u.q, u.gs[0], e))
	}
	r.targets = u.targetsAt(u.gs[0], invs)
	n := len(u.q.hyps)
	r.fixed = world{u: u, prelude: w.prelude, where: w.where, hyps: &n}
	r.eager() // after n: a fixed state needs no instances

	return r
}

// maxEager bounds the instances eager adds per init condition.
const maxEager = 256

// eager adds, before any state is tried, each skipped init condition's instances at the world's machines of its
// kinds, the keys it reads and the ints its guards bound, up to maxEager: every instance holds where the condition
// does, and they spare the refining rounds that would add them one broken state at a time.
func (r *refiner) eager() {
	u := r.u
	for j, i := range u.quantified {
		e := u.v.prog.Proofs.Inits[i]
		bound, _, _, _ := peel(e)
		opts := make([][]instAt, len(bound))
		for b, p := range bound {
			t := u.v.s.ty(p.Type)
			switch u.v.s.of(t, e.pos()) {
			case sortM:
				decl := u.v.prog.MachineByID[t.name]
				for k, ref := range u.v.refs() {
					if decl == nil || u.kinds == nil || u.kinds[k] == decl {
						opts[b] = append(opts[b], instAt{key: -1, lit: ref.String()})
					}
				}
				if decl == nil {
					opts[b] = append(opts[b], instAt{key: -1, lit: nullM.String()})
				}
			case sortInt:
				for _, c := range intCands(e, p.Name) {
					opts[b] = append(opts[b], instAt{key: -1, lit: intLit(c).String()})
				}
			}
			for k, kc := range u.keys {
				if r.paths[j][b][kc.path] {
					opts[b] = append(opts[b], instAt{key: k})
				}
			}
			if len(opts[b]) == 0 {
				break
			}
		}
		for _, at := range product(opts, maxEager) {
			u.q.assume(u.instance(u.gs[0], inst{init: i, at: at}))
		}
	}
}

// product is every combination of one of each of opts, up to limit.
func product[T any](opts [][]T, limit int) [][]T {
	out := [][]T{nil}
	for _, o := range opts {
		var next [][]T
		for _, at := range out {
			for _, a := range o {
				if len(next) < limit {
					next = append(next, append(slices.Clone(at), a))
				}
			}
		}
		out = next
	}
	return out
}

// interval is the ints lo..hi.
type interval struct{ lo, hi int64 }

var allInts = []interval{{math.MinInt64, math.MaxInt64}} // shared: never append to it in place

// intCands are the ints named by e's subexpressions that bound variable name to a few: few enough to instantiate at.
// Forms intDomain doesn't read leave those ints to refining.
func intCands(e Expr, name string) []int64 {
	seen := map[int64]bool{}
	var walk func(x Expr)
	walk = func(x Expr) {
		if few(intDomain(x, name, 0), seen) {
			return
		}
		switch x := x.(type) {
		case *BinaryExpr:
			walk(x.X)
			walk(x.Y)
		case *UnaryExpr:
			walk(x.X)
		case *CallExpr:
			for _, a := range x.Args {
				walk(a)
			}
		case *QuantExpr:
			walk(x.Body)
		}
	}
	walk(e)
	return slices.Sorted(maps.Keys(seen))
}

// few adds the ints in ivs to seen when they are few.
func few(ivs []interval, seen map[int64]bool) bool {
	size := int64(0)
	for _, iv := range ivs {
		if iv.lo == math.MinInt64 || iv.hi == math.MaxInt64 || iv.hi-iv.lo >= 64 {
			return false
		}
		size += iv.hi - iv.lo + 1
	}
	if size == 0 || size > 64 {
		return false
	}
	for _, iv := range ivs {
		for c := iv.lo; c <= iv.hi; c++ {
			seen[c] = true
		}
	}
	return true
}

// intDomain is where bool expression e can hold as name varies, as intervals: allInts when it can't tell. It reads
// literal bounds only, unlike guardDomain, which evaluates them on a machine.
func intDomain(e Expr, name string, depth int) []interval {
	isName := func(x Expr) bool { id, ok := x.(*IdentExpr); return ok && id.Name == name }
	switch e := e.(type) {
	case *BinaryExpr:
		switch e.Op {
		case "&&":
			return intersect(intDomain(e.X, name, depth), intDomain(e.Y, name, depth))
		case "||":
			x, y := intDomain(e.X, name, depth), intDomain(e.Y, name, depth)
			if slices.Equal(x, allInts) || slices.Equal(y, allInts) {
				return allInts
			}
			return append(slices.Clone(x), y...)
		}
		op, c, ok := e.Op, int64(0), false
		switch {
		case isName(e.X):
			c, ok = litIntExpr(e.Y)
		case isName(e.Y):
			c, ok = litIntExpr(e.X)
			op = flipped[op]
		}
		if !ok {
			return allInts
		}
		switch op {
		case "==":
			return []interval{{c, c}}
		case "<":
			if c == math.MinInt64 {
				return nil
			}
			return []interval{{math.MinInt64, c - 1}}
		case "<=":
			return []interval{{math.MinInt64, c}}
		case ">":
			if c == math.MaxInt64 {
				return nil
			}
			return []interval{{c + 1, math.MaxInt64}}
		case ">=":
			return []interval{{c, math.MaxInt64}}
		}
	case *CallExpr:
		if e.Pure == nil || e.Pure.Body == nil || depth >= 4 {
			return allInts
		}
		out := allInts
		for k, a := range e.Args {
			if isName(a) && k < len(e.Pure.Params) {
				out = intersect(out, intDomain(e.Pure.Body, e.Pure.Params[k].Name, depth+1))
			}
		}
		return out
	}
	return allInts
}

// litIntExpr is x's value when x is an int literal, negated or not.
func litIntExpr(x Expr) (int64, bool) {
	switch x := x.(type) {
	case *LitExpr:
		v, ok := x.V.(IntV)
		return int64(v), ok
	case *UnaryExpr:
		if l, ok := x.X.(*LitExpr); ok && x.Op == "-" {
			v, ok := l.V.(IntV)
			return -int64(v), ok
		}
	}
	return 0, false
}

func intersect(a, b []interval) []interval {
	var out []interval
	for _, x := range a {
		for _, y := range b {
			if lo, hi := max(x.lo, y.lo), min(x.hi, y.hi); lo <= hi {
				out = append(out, interval{lo, hi})
			}
		}
	}
	return out
}

// check says whether the initial state, model's, meets the skipped init conditions; where it breaks one, it
// adds that one's instances where it breaks to the relaxation, which then excludes the state. Unknown: the solver
// can't tell, or the instances run past maxInstances.
func (r *refiner) check(ctx context.Context, bin string, timeout time.Duration, mbqi bool, model *smt.Solver,
	state pins) (smt.Result, error) {
	keys := keyTexts(r.u.keys)
	vals, err := model.Values(keys)
	if err != nil {
		return smt.Unknown, err
	}
	alone := state.term()
	for i, k := range r.u.keys { // the keys too: otherwise the solver searches for keys that hold the state
		state.add(k.t, vals[i], nil)
	}
	fixed := "(assert " + state.term().String() + ")"
	// One check for all conditions: the model shows which it breaks, the rest come up in later rounds.
	viols := make([]term, len(r.targets))
	ask := append([]string(nil), keys...)
	for j, t := range r.targets {
		viols[j] = t.viol
		ask = append(ask, t.viol.String())
		for _, w := range t.witnesses {
			ask = append(ask, w.c.String())
		}
	}
	anyViol := r.u.q.assert(or(viols...), Pos{})
	s, res, err := r.fixed.once(ctx, bin, timeout, mbqi && !r.plain, fixed, anyViol)
	if _, failed := solverFailed(ctx, err); failed && mbqi && !r.plain { // cvc5 rejects some array queries with mbqi
		r.plain = true
		s, res, err = r.fixed.once(ctx, bin, timeout, false, fixed, anyViol)
	}
	if err == nil && res == smt.Sat {
		vals, err = s.Values(ask)
	}
	if s != nil {
		_ = s.Close()
	}
	if _, failed := solverFailed(ctx, err); failed || errors.Is(err, smt.ErrOverdue) || res == smt.Unknown {
		return smt.Unknown, nil
	}
	if err != nil {
		return smt.Unknown, err
	}
	if res == smt.Unsat {
		return smt.Sat, nil
	}
	keyVals, vals := vals[:len(keys)], vals[len(keys):]
	excluded := false
	for j, t := range r.targets {
		n := len(t.witnesses)
		broke, witness := vals[0].String() == "true", vals[1:1+n]
		vals = vals[1+n:]
		if !broke || n == 0 {
			continue
		}
		for _, in := range r.u.breaking(r.u.quantified[j], r.paths[j], witness, keyVals) {
			r.u.q.assume(r.u.instance(r.u.gs[0], in))
			r.added++
			excluded = true
		}
	}
	if !excluded { // no instance to add: the state goes if no pure function or foreign type makes it meet the conditions
		res, err := r.fixed.sat(ctx, bin, timeout, mbqi && !r.plain, "(assert "+alone.String()+")", r.u.q.assert(and(r.skipped...), Pos{}))
		if err != nil || res != smt.Unsat {
			return smt.Unknown, err
		}
		r.u.q.assume(not(alone))
	}
	if r.added > maxInstances {
		return smt.Unknown, nil
	}
	return smt.Unsat, nil
}

func keyTexts(keys []keyConst) []string {
	out := make([]string, len(keys))
	for i, k := range keys {
		out[i] = k.t.String()
	}
	return out
}

// breaking are up to maxBreaking instances of init condition i where a model breaks it: at the values witness, which the condition
// may name, and at the world's keys, at paths, that take them, as an instance at a key excludes it wherever it moves. A foreign
// type's value has a name only at a key: none without.
func (u *unrolling) breaking(i int, paths []map[string]bool, witness, keyVals []smt.Sexp) []inst {
	lit := inst{init: i}
	opts := make([][]instAt, len(witness))
	for b, val := range witness {
		lit.at = append(lit.at, instAt{key: -1, lit: val.String()})
		for k, kc := range u.keys {
			if paths[b][kc.path] && keyVals[k].String() == val.String() {
				opts[b] = append(opts[b], instAt{key: k})
			}
		}
		if len(opts[b]) == 0 {
			if holdsForeign(val) {
				return nil
			}
			opts[b] = []instAt{lit.at[b]}
		}
	}
	out := make([]inst, 0, maxBreaking+1)
	for _, at := range product(opts, maxBreaking) {
		out = append(out, inst{init: i, at: at})
	}
	if !slices.ContainsFunc(witness, holdsForeign) && !slices.ContainsFunc(out, func(in inst) bool { return slices.Equal(in.at, lit.at) }) {
		out = append(out, lit)
	}
	return out
}

// keyPaths are, for each bound variable of init condition e, the paths of the sets and maps it is a key of: x in
// a.s, a.m[x].
func keyPaths(e Expr) []map[string]bool {
	bound, _, premises, core := peel(e)
	out := make([]map[string]bool, len(bound))
	for b := range bound {
		out[b] = map[string]bool{}
	}
	use := func(x, coll Expr) {
		id, ok := x.(*IdentExpr)
		if !ok {
			return
		}
		if p, ok := collPath(coll); ok {
			for b, bv := range bound {
				if bv.Name == id.Name {
					out[b][p] = true
				}
			}
		}
	}
	for _, x := range append(premises, core) {
		inspect(x, func(x Expr) {
			switch x := x.(type) {
			case *IndexExpr:
				use(x.Idx, x.X)
			case *BinaryExpr:
				if x.Op == "in" {
					use(x.X, x.Y)
				}
			}
		})
	}
	return out
}

// collPath is the path of a machine's or spec's set or map, as keyConst has it.
func collPath(e Expr) (string, bool) {
	switch e := e.(type) {
	case *FieldExpr:
		if e.Machine != nil || e.Spec != nil {
			return e.Name, true
		}
		if p, ok := collPath(e.X); ok && e.Event == "" {
			return p + "." + e.Name, true
		}
	case *TupleIdxExpr:
		if p, ok := collPath(e.X); ok {
			return p + "." + strconv.Itoa(e.Idx), true
		}
	case *IndexExpr:
		if p, ok := collPath(e.X); ok {
			return p + "[]", true
		}
	}
	return "", false
}
