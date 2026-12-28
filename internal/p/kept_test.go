package p

import (
	"math/rand/v2"
	"testing"
)

// TestKept: a goal is kept where one assumption is all of it, word for word.
func TestKept(t *testing.T) {
	hyps := []string{"(assert (=> (> a 0) (> b 0)))", "(assert (> c 0))", "(assert (not (> d 0)))"}
	for _, tc := range []struct {
		name string
		c    check
		want bool
	}{
		{"an assumption", check{negation: "(assert (not (> c 0)))"}, true},
		{"a negated one", check{negation: "(assert (not (not (> d 0))))"}, true},
		{"its negation", check{negation: "(assert (not (> d 0)))"}, false},
		{"part of one", check{negation: "(assert (not (> b 0)))"}, false},
		{"another constant", check{negation: "(assert (not (> e 0)))"}, false},
		{"not a negation", check{negation: "(assert (> c 0))"}, false},
		{"false", check{negation: "(assert false)"}, false},
		{"whether the assumptions contradict", check{consistent: true}, false},
	} {
		tc.c.hyps = hyps
		if got := tc.c.kept(); got != tc.want {
			t.Errorf("%s: kept %v, want %v", tc.name, got, tc.want)
		}
	}
}

// TestFollows: each place in a formula where a set may have more elements, and where it may not.
func TestFollows(t *testing.T) {
	set, k, i, b := atom("A"), atom("k"), atom("i"), atom("b")
	in, more := sel(set, i), sel(store(set, k, smtTrue), i)
	less := sel(store(set, k, smtFalse), i)
	forallIn := func(q string, body func(v term) term) term {
		v := boundVar("v")
		return quant(q, []term{v}, []string{"Int"}, body(v))
	}
	r := func(q, sort string, x, y int) term { // q v. q w. R(v or w, v or w)
		vs := []term{boundVar("v"), boundVar("w")}
		return quant(q, vs[:1], []string{sort}, quant("exists", vs[1:], []string{"Int"}, app("R", vs[x], vs[y])))
	}
	w := boundVar("w")
	for _, tc := range []struct {
		name string
		h, g term
		want bool
	}{
		{"the same", in, in, true},
		{"added", in, more, true},
		{"added in the assumption", more, in, false},
		{"removed", in, less, false},
		{"another element", in, sel(store(set, k, smtTrue), k), false},
		{"another set", in, sel(store(atom("B"), k, smtTrue), i), false},
		{"not", not(in), not(more), false},
		{"not, the other way", not(more), not(in), true},
		{"not not", not(not(in)), not(not(more)), true},
		{"and", and(b, in), and(b, more), true},
		{"or", or(b, in), or(b, more), true},
		{"left of =>", implies(in, b), implies(more, b), false},
		{"left of =>, the other way", implies(more, b), implies(in, b), true},
		{"right of =>", implies(b, in), implies(b, more), true},
		{"=> of three", app("=>", b, in, b), app("=>", b, more, b), false},
		{"=", eq(in, b), eq(more, b), false},
		{"if", ite(in, b, k), ite(more, b, k), false},
		{"an argument", app("f", in), app("f", more), false},
		{"forall", forallIn("forall", func(v term) term { return sel(set, v) }),
			forallIn("forall", func(v term) term { return sel(store(set, k, smtTrue), v) }), true},
		{"exists", forallIn("exists", func(v term) term { return sel(set, v) }),
			forallIn("exists", func(v term) term { return sel(store(set, k, smtTrue), v) }), true},
		{"forall and exists", forallIn("exists", func(v term) term { return sel(set, v) }),
			forallIn("forall", func(v term) term { return sel(set, v) }), false},
		{"variables renamed", r("forall", "Int", 0, 1), r("forall", "Int", 0, 1), true},
		{"variables swapped", r("forall", "Int", 0, 1), r("forall", "Int", 1, 0), false},
		{"one variable for two", r("forall", "Int", 0, 1), r("forall", "Int", 1, 1), false},
		{"another sort", r("forall", "Int", 0, 1), r("forall", "Ref", 0, 1), false},
		{"one variable bound twice", r("forall", "Int", 0, 1),
			quant("forall", []term{w}, []string{"Int"}, quant("exists", []term{w}, []string{"Int"}, app("R", w, w))), false},
	} {
		if got := follows(tc.h, tc.g); got != tc.want {
			t.Errorf("%s: follows(%s, %s) = %v, want %v", tc.name, tc.h, tc.g, got, tc.want)
		}
	}
}

// TestFollowsRandom: whatever follows says of random formulas over sets of two elements holds for every value of
// their constants.
func TestFollowsRandom(t *testing.T) {
	rnd := rand.New(rand.NewPCG(1, 2)) //nolint:gosec // a test's formulas
	sets, elems := []term{atom("A"), atom("B")}, []term{atom("k"), atom("i")}
	// formula makes h and g alike, each set with elements added at random; vars are the bound ones in scope, of each
	var formula func(depth int, hv, gv []term) (h, g term)
	element := func(hv, gv []term) (h, g term) {
		n := rnd.IntN(len(elems) + len(hv))
		if n < len(elems) {
			return elems[n], elems[n]
		}
		return hv[n-len(elems)], gv[n-len(elems)]
	}
	formula = func(depth int, hv, gv []term) (h, g term) {
		if depth == 0 || rnd.IntN(8) == 0 {
			s := sets[rnd.IntN(2)]
			hs, gs := s, s
			for range rnd.IntN(3) {
				a, b := element(hv, gv)
				if rnd.IntN(6) == 0 {
					hs = store(hs, a, smtTrue)
				}
				if rnd.IntN(3) == 0 {
					in := smtTrue
					if rnd.IntN(12) == 0 {
						in = smtFalse
					}
					gs = store(gs, b, in)
				}
			}
			a, b := element(hv, gv)
			if rnd.IntN(20) == 0 {
				_, b = element(hv, gv)
			}
			return sel(hs, a), sel(gs, b)
		}
		a, c := formula(depth-1, hv, gv)
		switch op := []string{"and", "or", "=>", "=", "not", "ite", "forall", "exists"}[rnd.IntN(8)]; op {
		case "not":
			return not(a), not(c)
		case "ite":
			b, d := formula(depth-1, hv, gv)
			e, f := formula(depth-1, hv, gv)
			return app(op, a, b, e), app(op, c, d, f)
		case "forall", "exists":
			v, w := boundVar("v"), boundVar("w")
			a, c = formula(depth-1, append(hv[:len(hv):len(hv)], v), append(gv[:len(gv):len(gv)], w))
			return quant(op, []term{v}, []string{"Int"}, a), quant(op, []term{w}, []string{"Int"}, c)
		default:
			b, d := formula(depth-1, hv, gv)
			return app(op, a, b), app(op, c, d)
		}
	}
	followed, changed := 0, 0
	for range 100_000 {
		h, g := formula(1+rnd.IntN(4), nil, nil)
		if !follows(h, g) {
			continue
		}
		followed++
		if h.String() != g.String() {
			changed++
		}
		for bits := range 64 {
			env := map[term]int{sets[0]: bits & 3, sets[1]: bits >> 2 & 3, elems[0]: bits >> 4 & 1, elems[1]: bits >> 5}
			if value(h, env) == 1 && value(g, env) == 0 {
				t.Fatalf("follows(%s, %s), but not with %v", h, g, env)
			}
		}
	}
	if changed < 10_000 {
		t.Errorf("%d pairs followed, %d with a set changed: too few to say much", followed, changed)
	}
}

// value is t's where elements are 0 and 1, sets their bits, and false and true 0 and 1.
func value(t term, env map[term]int) int {
	if v, ok := env[t]; ok {
		return v
	}
	if t == smtTrue || t == smtFalse {
		return map[term]int{smtTrue: 1}[t]
	}
	if t.kind == quantNode {
		var vs [2]int
		for x := range vs {
			env[t.vars[0]] = x
			vs[x] = value(t.args[0], env)
		}
		delete(env, t.vars[0])
		if t.text == "forall" {
			return vs[0] & vs[1]
		}
		return vs[0] | vs[1]
	}
	a, b := value(t.args[0], env), 0
	if len(t.args) > 1 {
		b = value(t.args[1], env)
	}
	switch t.text {
	case "and":
		return a & b
	case "or":
		return a | b
	case "=>":
		return 1 - a | b
	case "not":
		return 1 - a
	case "ite":
		if a == 1 {
			return b
		}
		return value(t.args[2], env)
	case fSelect:
		return a >> b & 1
	case "store":
		return a&^(1<<b) | value(t.args[2], env)<<b
	}
	if a == b { // =
		return 1
	}
	return 0
}
