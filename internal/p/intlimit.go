package p

import (
	"maps"
	"slices"
	"sync"
)

// intLimit is the ints that the axioms' and init conditions' quantifiers range over in a check's world, where every int
// would leave the solver listing tables forever. Only those acting as a forall are limited: that can allow more worlds,
// so give a false bug, but never drop one and hide a bug.
type intLimit struct {
	ints      func() []Value // listed when first needed: with no quantifier limited there may be any number
	universal map[*QuantExpr]bool
	used      bool // a quantifier was limited
}

func (prog *Program) newIntLimit(r IntRange) *intLimit {
	return &intLimit{universal: prog.universal(), ints: sync.OnceValue(func() (out []Value) {
		for n := r.Lo; n <= r.Hi; n++ {
			out = append(out, IntV(n))
		}
		return out
	})}
}

// maxListedInts is how wide Options.PureInts may be where each int is listed: two nested foralls then take 9 s.
const maxListedInts = 64

// listable is an error when r is wider than maxListedInts and something lists its ints. A pure function that only gives
// an int doesn't: the solver gets the two bounds.
func (prog *Program) listable(r IntRange, s *sorts) error {
	if uint(r.Hi)-uint(r.Lo) < maxListedInts { //nolint:gosec // wraps to the right width
		return nil
	}
	wide := func(pos Pos, what string) error {
		return errAt(pos, "%s, so check.pure-ints can have at most %d ints, not %s", what, maxListedInts, r)
	}
	isInt := func(p Param) bool { return s.ty(p.Type).kind == kInt }
	for _, d := range prog.bodyless() {
		if slices.ContainsFunc(d.Params, isInt) {
			return wide(d.Pos, "pure "+d.Name+" takes an int")
		}
		if ret := s.ty(d.Ret); ret.kind == kSet && ret.elem.kind == kInt {
			return wide(d.Pos, "pure "+d.Name+" gives a set[int]")
		}
	}
	universal := prog.universal()
	for _, e := range slices.SortedFunc(maps.Keys(universal), func(a, b *QuantExpr) int { return a.compare(b.Pos) }) {
		if universal[e] && slices.ContainsFunc(e.Bound, isInt) {
			return wide(e.Pos, "a quantifier over int acts as a forall")
		}
	}
	return nil
}

// values are the ints e's int variables take; none when e isn't limited. Shared: not to be changed.
func (l *intLimit) values(e *QuantExpr) []Value {
	if l == nil || !l.universal[e] {
		return nil
	}
	l.used = true
	return l.ints()
}

// universal are the quantifiers that act as a forall wherever the axioms and init conditions read them: a forall not
// negated, an exists negated. One read both ways, as under ==, isn't.
func (prog *Program) universal() map[*QuantExpr]bool {
	type reading struct {
		d        *PureDecl
		pos, neg bool
	}
	out, seen, depth := map[*QuantExpr]bool{}, map[reading]bool{}, 0
	var read, walk func(e Expr, pos, neg bool) // pos: e's holding can make the condition hold; neg: its failing can
	walk = func(e Expr, pos, neg bool) { deep(&depth, func() { read(e, pos, neg) }) }
	read = func(e Expr, pos, neg bool) {
		switch e := e.(type) {
		case *UnaryExpr:
			if e.Op == "!" {
				walk(e.X, neg, pos)
				return
			}
		case *BinaryExpr:
			switch e.Op {
			case "&&", "||":
				walk(e.X, pos, neg)
				walk(e.Y, pos, neg)
				return
			case opImplies:
				walk(e.X, neg, pos)
				walk(e.Y, pos, neg)
				return
			}
		case *QuantExpr:
			forall := pos != neg && e.Exists == neg
			if before, ok := out[e]; ok { // in a pure function read before
				forall = forall && before
			}
			out[e] = forall
			walk(e.Body, pos, neg)
			return
		case *CallExpr:
			if r := (reading{e.Pure, pos, neg}); e.Pure != nil && e.Pure.Body != nil && !seen[r] {
				seen[r] = true
				walk(e.Pure.Body, pos, neg)
			}
		}
		inspect1(e, func(Expr) {}, func(x Expr) { walk(x, true, true) })
	}
	for _, es := range [][]Expr{prog.Proofs.Axioms, prog.Proofs.Inits} {
		for _, e := range es {
			walk(e, true, false)
		}
	}
	return out
}
