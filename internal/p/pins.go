package p

import (
	"slices"
	"strconv"
	"strings"

	"github.com/pogo-p/pogo/internal/smt"
)

// pins say which values terms have in a model, for another query. The solver can't read a foreign type's values back, so each is a
// variable there: states that differ only in which values they hold are one.
type pins struct {
	v    *verifier
	same []term
	vars []foreignVar
}

const foreignPrefix = "|foreign." // of a foreignVar's name

// foreignVar is a variable for val, a value that a model gives a foreign type.
type foreignVar struct{ name, sort, val string }

// add says that t has the model's value val; keys are sameAs's.
func (ps *pins) add(t term, val smt.Sexp, keys []keyConst) {
	ps.same = append(ps.same, ps.v.sameAs(t, ps.named(val), keys))
}

// named is val with a variable for each foreign type's value but null.
func (ps *pins) named(val smt.Sexp) smt.Sexp {
	if !val.IsList {
		return val
	}
	if isForeign(val) {
		text := val.String()
		i := slices.IndexFunc(ps.vars, func(v foreignVar) bool { return v.val == text })
		if i < 0 {
			i = len(ps.vars)
			ps.vars = append(ps.vars, foreignVar{foreignPrefix + strconv.Itoa(i) + "|", val.List[2].String(), text})
		}
		return smt.Sexp{Atom: ps.vars[i].name}
	}
	out := smt.Sexp{IsList: true, List: make([]smt.Sexp, len(val.List))}
	for i, e := range val.List {
		out.List[i] = ps.named(e)
	}
	return out
}

// isForeign says val is a model's value of a declared sort, (as @name sort).
func isForeign(val smt.Sexp) bool {
	return len(val.List) == 3 && val.List[0].Atom == "as" && strings.HasPrefix(val.List[1].Atom, "@")
}

// holdsForeign says val holds such a value.
func holdsForeign(val smt.Sexp) bool {
	return isForeign(val) || slices.ContainsFunc(val.List, holdsForeign)
}

// term says that all of it holds, for some values that differ from each other.
func (ps *pins) term() term {
	if len(ps.vars) == 0 {
		return and(ps.same...)
	}
	var bound []string
	var all []term
	for i, v := range ps.vars {
		bound = append(bound, "("+v.name+" "+v.sort+")")
		for _, w := range ps.vars[:i] {
			if w.sort == v.sort {
				all = append(all, not(eq(atom(w.name), atom(v.name))))
			}
		}
	}
	// whole, as text: the names are bound only in it
	return atom("(exists (" + strings.Join(bound, " ") + ") " + and(append(all, ps.same...)...).String() + ")")
}
