package p

import (
	"encoding/binary"
	"fmt"
	"iter"
	"slices"
	"strings"
)

// expand yields one test per selected assignment, the way P's compiler does: every assignment (first parameter
// varying fastest) that satisfies assume, or with t-wise, a greedy covering subset of them. Assignments are made one
// at a time, so a huge product of domains starts checking at once and never sits in memory.
func (prog *Program) expand(t *TestDecl) iter.Seq2[*TestDecl, error] {
	return func(yield func(*TestDecl, error) bool) {
		emit := func(a []int) bool { return yield(prog.instance(t, a), nil) }
		var err error
		if pt := t.Param; pt.Twise != 0 && pt.Twise < len(pt.Domain) {
			err = cover(prog.assignments(t), pt.Domain, pt.Twise, emit)
		} else {
			for a, e := range prog.assignments(t) {
				if err = e; err != nil || !emit(a) {
					break
				}
			}
		}
		if err != nil {
			yield(nil, err)
		}
	}
}

// assignments yields each assignment (a value index per parameter, reused between yields) that satisfies assume.
func (prog *Program) assignments(t *TestDecl) iter.Seq2[[]int, error] {
	return func(yield func([]int, error) bool) {
		pt := t.Param
		for _, d := range pt.Domain {
			if len(d.Values) == 0 {
				return
			}
		}
		idx := make([]int, len(pt.Domain))
		params := slices.Clone(t.Params)
		m := prog.static(params)
		for {
			ok := true
			if pt.Assume != nil {
				var err error
				if ok, err = prog.assume(m, t, idx); err != nil {
					yield(nil, err)
					return
				}
			}
			if ok && !yield(idx, nil) || !next(idx, pt.Domain) {
				return
			}
		}
	}
}

// apply sets the parameters' values for one assignment in params.
func (prog *Program) apply(t *TestDecl, a []int, params []Value) {
	for j, d := range t.Param.Domain {
		params[prog.Params[d.Name].Index] = d.Values[a[j]]
	}
}

// instance is t with one assignment applied. Its Name is P's.
func (prog *Program) instance(t *TestDecl, a []int) *TestDecl {
	c := *t
	c.Param, c.Params = nil, slices.Clone(t.Params)
	prog.apply(t, a, c.Params)
	var all, varied []string
	for j, d := range t.Param.Domain {
		part := d.Name + "_" + mangle(d.Values[a[j]])
		all = append(all, part)
		if len(d.Values) > 1 {
			varied = append(varied, part)
		}
	}
	c.Name, c.Short = t.Name+"___"+strings.Join(all, "__"), t.Name
	if varied != nil {
		c.Short += "___" + strings.Join(varied, "__")
	}
	return &c
}

// next advances idx like an odometer whose first digit turns fastest; false once it wraps.
func next(idx []int, domain []ParamDomain) bool {
	for i := range idx {
		if idx[i]++; idx[i] < len(domain[i].Values) {
			return true
		}
		idx[i] = 0
	}
	return false
}

// mangle is how P spells a parameter value in a test name.
func mangle(v Value) string {
	if i, ok := v.(IntV); ok && i < 0 {
		return "neg" + (-i).String()
	}
	return v.String()
}

// assume evaluates the test's assume expression under one assignment, on m from static.
func (prog *Program) assume(m *machine, t *TestDecl, idx []int) (bool, error) {
	prog.apply(t, idx, m.r.test.Params)
	v, err := m.evalStatic(t.Param.Assume)
	if err != nil {
		return false, fmt.Errorf("%s: test %s: assume: %w", t.Pos, t.Name, err)
	}
	b, ok := v.(BoolV)
	if !ok {
		return false, fmt.Errorf("%s: test %s: assume is not a bool", t.Pos, t.Name)
	}
	return bool(b), nil
}

// cover emits assignments greedily until every t-way combination of values that some assignment has is covered:
// each round takes the earliest assignment covering the most combinations still open, as P's compiler does. Rounds
// re-enumerate the assignments rather than hold them, so memory is one entry per combination of values.
func cover(assignments iter.Seq2[[]int, error], domain []ParamDomain, t int, emit func([]int) bool) error {
	combos := combinations(len(domain), t)
	var buf []byte
	key := func(a []int, c int) string { // combination c with a's values; a map key, as dense indexes could overflow
		buf = binary.AppendVarint(buf[:0], int64(c))
		for _, p := range combos[c] {
			buf = binary.AppendVarint(buf, int64(a[p]))
		}
		return string(buf)
	}
	open := map[string]bool{}
	for a, err := range assignments {
		if err != nil {
			return err
		}
		for c := range combos {
			open[key(a, c)] = true
		}
	}
	best := make([]int, len(domain))
	for len(open) > 0 {
		bestN := 0
		for a, err := range assignments {
			if err != nil {
				return err
			}
			n := 0
			for c := range combos {
				if open[key(a, c)] {
					n++
				}
			}
			if n > bestN { // a picked assignment scores 0, so it is never picked again
				bestN = n
				copy(best, a)
			}
		}
		for c := range combos {
			delete(open, key(best, c))
		}
		if !emit(slices.Clone(best)) {
			return nil
		}
	}
	return nil
}

// combinations lists the k-element subsets of 0..n-1.
func combinations(n, k int) [][]int {
	if k == 0 {
		return [][]int{{}}
	}
	var out [][]int
	for i := 0; i+k <= n; i++ {
		for _, rest := range combinations(n-i-1, k-1) {
			c := []int{i}
			for _, r := range rest {
				c = append(c, i+1+r)
			}
			out = append(out, c)
		}
	}
	return out
}
