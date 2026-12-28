package p

import (
	"slices"
	"strconv"
	"strings"
)

// indirection rewrites terms over arrays (P's sets, maps and machine variables) that cvc5 rejects with model-based
// instantiation. An array that is only read becomes a function, which says the same. A quantifier over arrays ranges
// over references, an uninterpreted sort per array sort with a function to the array: a model of the original terms is
// one of the rewritten ones, each array its own reference, so refuting those refutes the original, not vice versa.
type indirection struct {
	sorts interned[string] // the array sorts quantified over
	funs  map[term]bool    // the constants that became functions
	done  map[term]term    // terms rewritten; a variable over arrays becomes the array its reference stands for
}

// arrayConst is a query's constant of an array sort, declared by its decls[decl].
type arrayConst struct {
	c    term
	sort string
	decl int
}

// function declares a as a function; "" if its index sort isn't a plain name.
func (a arrayConst) function() string {
	from, value, _ := strings.Cut(strings.TrimSuffix(strings.TrimPrefix(a.sort, "(Array "), ")"), " ")
	if strings.HasPrefix(from, "(") {
		return ""
	}
	return "(declare-fun " + a.c.text + " (" + from + ") " + value + ")"
}

// indirect is the consistency check of q's assumptions hyps after the declarations in prelude and the axioms,
// rewritten; nil if nothing in it changes. It may run beside an encoding: it changes neither q nor the sorts.
func indirect(prelude []string, axioms []term, q *query, hyps []term) []string {
	in := &indirection{funs: map[term]bool{}, done: map[term]term{}}
	whole, defs, decls := usedWhole(hyps), strings.Join(q.defs, "\n"), slices.Clone(q.decls)
	for _, a := range q.arrays {
		if f := a.function(); f != "" && !whole[a.c] && !strings.Contains(defs, a.c.text) {
			in.funs[a.c], decls[a.decl] = true, f
		}
	}
	axioms, hyps = in.terms(axioms), in.terms(hyps)
	if len(in.sorts.list) == 0 && len(in.funs) == 0 {
		return nil
	}
	return slices.Concat(prelude, in.decls(), assertAll(axioms), decls, q.defs, assertAll(hyps))
}

// usedWhole are the atoms ts use other than by reading them as an array.
func usedWhole(ts []term) map[term]bool {
	whole, seen := map[term]bool{}, map[term]bool{}
	var walk func(ts []term)
	walk = func(ts []term) {
		for _, t := range ts {
			switch {
			case t.kind == atomNode:
				whole[t] = true
			case seen[t]:
			case t.text == fSelect && t.args[0].kind == atomNode:
				seen[t] = true
				walk(t.args[1:])
			default:
				seen[t] = true
				walk(t.args)
			}
		}
	}
	walk(ts)
	return whole
}

// decls declare the references, one of them to the empty set or map: contradictions often need a missing key.
func (in *indirection) decls() []string {
	var out []string
	for k, sort := range in.sorts.list {
		n := strconv.Itoa(k)
		ref, deref, empty := sym("ref", n), sym("deref", n), con("ref", "empty", n)
		out = append(out, "(declare-sort "+ref+" 0)", "(declare-fun "+deref+" ("+ref+") "+sort+")",
			"(declare-const "+empty.text+" "+ref+")", "(assert "+isEmpty(app(deref, empty), sort).String()+")")
	}
	return out
}

func (in *indirection) terms(ts []term) []term {
	out := make([]term, len(ts))
	for i, t := range ts {
		out[i] = in.term(t)
	}
	return out
}

// term is t rewritten; t itself, as equal terms are one node, if nothing in it changes.
func (in *indirection) term(t term) term {
	if r, ok := in.done[t]; ok {
		return r
	}
	r := t
	switch t.kind {
	case atomNode, varNode:
	case appNode:
		if t.text == fSelect && in.funs[t.args[0]] {
			r = app(t.args[0].text, in.term(t.args[1]))
		} else {
			r = app(t.text, in.terms(t.args)...)
		}
	case letNode:
		args := in.terms(t.args)
		last := len(args) - 1
		r = let(t.vars, args[:last], args[last])
	case quantNode:
		sorts := slices.Clone(t.sorts)
		for i, v := range t.vars {
			if strings.HasPrefix(sorts[i], "(Array ") {
				k, _ := in.sorts.add(sorts[i], sorts[i])
				n := strconv.Itoa(k)
				in.done[v], sorts[i] = app(sym("deref", n), v), sym("ref", n)
			}
		}
		if args := in.terms(t.args); len(args) == 2 {
			r = quantPat(t.vars, sorts, args[1], args[0])
		} else {
			r = quant(t.text, t.vars, sorts, args[0])
		}
	}
	in.done[t] = r
	return r
}
