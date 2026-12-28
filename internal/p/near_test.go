package p

import (
	"slices"
	"strings"
	"testing"
)

// TestNear: each step takes in the assumptions sharing a constant with those before, and those naming none; the
// constants nothing names go undeclared.
func TestNear(t *testing.T) {
	q := &query{
		decls: []string{"(declare-sort S 0)", "(declare-const |v.1.a| Int)", "(declare-const |v.2.b| Int)",
			"(declare-const |v.3.c| Int)", "(declare-const |v.4.d| Int)", "(declare-const |v.11.e| Int)"},
		defs: []string{"(assert (= |v.1.a| |v.2.b|))", "(assert (= |v.2.b| |v.3.c|))", "(assert (= |v.3.c| |v.4.d|))",
			"(assert (= |v.11.e| 0))"},
		asserts: []string{"(assert (forall ((x S)) (= x x)))", "(assert (> |v.3.c| 0))",
			"(assert (or " + strings.Repeat("false ", nearSize/6) + "(= |v.11.e| 0)))"},
	}
	c := check{q: q, hyps: q.asserts, negation: "(assert (not (> |v.1.a| 0)))"}
	want := [][]string{
		{q.decls[0], q.decls[1], q.decls[2], q.defs[0], q.asserts[0], c.negation},
		{q.decls[0], q.decls[1], q.decls[2], q.decls[3], q.defs[0], q.defs[1], q.asserts[0], c.negation},
		{q.decls[0], q.decls[1], q.decls[2], q.decls[3], q.decls[4], q.defs[0], q.defs[1], q.defs[2], q.asserts[0],
			q.asserts[1], c.negation},
	}
	if got := c.near(); !slices.EqualFunc(got, want, slices.Equal) {
		t.Errorf("%q\nwant\n%q", got, want)
	}
	q.asserts = append(q.asserts, "(assert (< |v.1.a| 9))") // printed for a later round
	later := c
	later.hyps = q.asserts
	if got := later.near(); !slices.Contains(got[0], q.asserts[3]) {
		t.Errorf("an assumption printed after the first check is missing: %q", got[0])
	}
	alone := c
	alone.negation = "(assert false)"
	if got := alone.near(); len(got) != 1 {
		t.Errorf("%d scripts for a goal no assumption shares a constant with, want 1", len(got))
	}
	small := c
	small.hyps = c.hyps[:2]
	consistency := c
	consistency.consistent = true
	retry := c
	retry.cmds = []string{"(assert true)"}
	for name, c := range map[string]check{"small": small, "consistency": consistency, "retry": retry} {
		if got := c.near(); got != nil {
			t.Errorf("%s: %d scripts, want none", name, len(got))
		}
	}
}
