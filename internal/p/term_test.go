package p

import (
	"strconv"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/smt"
)

func TestTermInterning(t *testing.T) {
	x, one := atom("x"), atom("1")
	a, b := app("+", x, one), app("+", x, one)
	if a != b || a == app("+", one, x) || atom("x") != x {
		t.Fatal("equal terms aren't one node, or different ones are")
	}
	if v1, v2 := boundVar("|b.v|"), boundVar("|b.v|"); v1 == v2 {
		t.Fatal("two bound variables are one")
	}
	v, w := boundVar("|b.v|"), boundVar("|b.w|")
	body := app("+", v, w)
	q := quant("forall", []*tnode{v}, []string{"Int"}, body)
	if len(body.free) != 2 || len(q.free) != 1 || q.free[0] != w {
		t.Fatalf("free: body %d, forall %v", len(body.free), q.free)
	}
	l := let([]*tnode{v}, []*tnode{app("-", w)}, body)
	if len(l.free) != 1 || l.free[0] != w {
		t.Fatalf("free in let: %v", l.free)
	}
}

// TestTermSharing: a subterm used twice prints once, so a term that doubles at each level prints in linear size.
func TestTermSharing(t *testing.T) {
	x, y := atom("x"), atom("y")
	f := app("f", x, y)
	if got, want := app("g", f, f).String(), "(let ((|@1| (f x y))) (g |@1| |@1|))"; got != want {
		t.Errorf("got %s, want %s", got, want)
	}
	d := x
	for range 60 {
		d = app("+", d, d)
	}
	if n := len(d.String()); n > 60*40 {
		t.Errorf("doubling 60 times prints %d bytes", n)
	}
	// a subterm of a bound variable is shared inside its binder; a closed one outside is reused inside by name
	v := boundVar("|b.v|")
	inner := app("*", v, f)
	q := quant("forall", []*tnode{v}, []string{"Int"}, app("=", inner, inner))
	got := app("and", q, app("=", f, x)).String()
	if strings.Count(got, "(f x y)") != 1 || strings.Count(got, "(* ") != 1 {
		t.Errorf("not shared: %s", got)
	}
}

// TestTermMeaning: cvc5 finds a let-printed DAG equal to its fully inlined form, binders included.
func TestTermMeaning(t *testing.T) {
	bin, _, err := smt.Find()
	if err != nil {
		t.Skip(err)
	}
	s, err := smt.Start(t.Context(), bin)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()
	x, y := atom("x"), atom("y")
	v := boundVar("|b.v|")
	terms := []*tnode{x, y, app("+", x, y)}
	for i := range 12 { // a DAG over x and y, its subterms used many times
		a, b := terms[(i*7)%len(terms)], terms[(i*3+1)%len(terms)]
		switch i % 4 {
		case 0:
			terms = append(terms, app("+", a, b))
		case 1:
			terms = append(terms, app("ite", app("<", a, b), a, b))
		case 2:
			terms = append(terms, let([]*tnode{v}, []*tnode{a}, app("-", v, b)))
		default:
			terms = append(terms, app("*", a, atom(strconv.Itoa(i))))
		}
	}
	top := terms[len(terms)-1]
	w := boundVar("|b.w|")
	inner := app("+", w, top)
	formula := app("and", quant("exists", []*tnode{w}, []string{"Int"}, app("=", app("*", inner, inner), top)),
		app(">", top, x))
	if err := s.Do("(set-logic ALL)", "(declare-const x Int)", "(declare-const y Int)"); err != nil {
		t.Fatal(err)
	}
	for _, f := range []*tnode{app("=", top, atom("0")), formula} {
		if err := s.Do("(push 1)", "(assert (not (= "+f.String()+" "+inline(f)+")))"); err != nil {
			t.Fatal(err)
		}
		if r, err := s.Check(); err != nil || r != smt.Unsat {
			t.Fatalf("%v %v: %s", r, err, f)
		}
		if err := s.Do("(pop 1)"); err != nil {
			t.Fatal(err)
		}
	}
}

// inline prints n with no sharing.
func inline(n *tnode) string {
	switch n.kind {
	case atomNode:
		return n.text
	case varNode:
		var p termPrinter
		p.names = map[*tnode]string{}
		return p.varName(n)
	case appNode:
		out := "(" + n.text
		for _, a := range n.args {
			out += " " + inline(a)
		}
		return out + ")"
	case letNode:
		out := "(let ("
		for i, v := range n.vars {
			out += "(" + inline(v) + " " + inline(n.args[i]) + ")"
		}
		return out + ") " + inline(n.args[len(n.args)-1]) + ")"
	case quantNode: // below
	}
	out := "(" + n.text + " ("
	for i, v := range n.vars {
		out += "(" + inline(v) + " " + n.sorts[i] + ")"
	}
	return out + ") " + inline(n.args[0]) + ")"
}

// TestTermPrintsStably: the same formula over different bound variables prints the same, so checks dedup.
func TestTermPrintsStably(t *testing.T) {
	mk := func() string {
		x := boundVar("x")
		return quant("forall", []term{x}, []string{"Int"}, app(">", x, atom("0"))).String()
	}
	if a, b := mk(), mk(); a != b {
		t.Errorf("%s != %s", a, b)
	}
}
