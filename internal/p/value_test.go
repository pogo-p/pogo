package p

import (
	"math"
	"slices"
	"testing"

	"github.com/pogo-p/pogo/internal/smt"
)

func tup(vs ...Value) *TupleV { return &TupleV{Elems: vs} }

func TestSetMapOrderAndRemove(t *testing.T) {
	var s SetV // zero value usable
	for _, v := range []Value{IntV(3), StrV("a"), tup(IntV(1)), IntV(3), MachineV{ID: 2, Name: "M"}} {
		s.Add(v)
	}
	s.Remove(StrV("a"))
	if got := s.String(); got != "{3, <1>, M(2)}" || !s.Has(tup(IntV(1))) || s.Has(StrV("a")) {
		t.Fatalf("set %s", got)
	}
	var m MapV
	m.Put(StrV("x"), IntV(1))
	m.Put(StrV("y"), IntV(2))
	m.Put(StrV("x"), IntV(9))
	m.Remove(StrV("x"))
	m.Put(StrV("z"), IntV(3))
	if v, ok := m.Get(StrV("z")); !ok || v != IntV(3) || m.String() != `{"y": 2, "z": 3}` {
		t.Fatalf("map %s", m.String())
	}
}

func TestEqualIgnoresInsertionOrder(t *testing.T) {
	a, b := &SetV{}, &SetV{}
	a.Add(IntV(1))
	a.Add(IntV(2))
	b.Add(IntV(2))
	b.Add(IntV(1))
	if !Equal(a, b) || Equal(a, tup(IntV(1))) || !Equal(tup(a), tup(b)) {
		t.Fatal("set equality")
	}
	var outer SetV // sets of sets: the key ignores the inner order too
	outer.Add(a)
	if !outer.Has(b) {
		t.Fatal("nested set key")
	}
}

func TestSharedCollectionsCopyOnWrite(t *testing.T) {
	var m MapV
	m.Put(IntV(1), &SeqV{Elems: []Value{IntV(1)}})
	c := mutable(Copy(&m)).(*MapV)
	v, _ := c.Get(IntV(1))
	s := mutable(v).(*SeqV)
	s.Elems[0] = IntV(42)
	c.Put(IntV(1), s)
	c.Put(IntV(2), IntV(2))
	orig, _ := m.Get(IntV(1))
	if c == &m || orig.(*SeqV).Elems[0] != IntV(1) || m.Len() != 1 || !slices.Equal(c.Keys(), []Value{IntV(1), IntV(2)}) {
		t.Fatal("copy shares state")
	}
	if fresh := (&SeqV{}); mutable(fresh) != fresh {
		t.Fatal("an unshared collection was cloned")
	}
}

func TestLexTupleIndexAndEscapes(t *testing.T) {
	toks := lex("t.p", `x.0.1 "a\tb\"c" 1.5`, func(e *Error) { t.Fatal(e) })
	var got []string
	for _, tk := range toks[:len(toks)-1] {
		got = append(got, tk.text)
	}
	if want := []string{"x", ".", "0", ".", "1", "a\tb\"c", "1.5"}; !slices.Equal(got, want) {
		t.Fatalf("got %q", got)
	}
}

func TestModelLiterals(t *testing.T) {
	for _, f := range []float64{0.1 + 0.2, -2.5, math.Copysign(0, -1), math.Inf(1)} {
		es, err := smt.Parse(floatLit(f).String())
		if err != nil {
			t.Fatal(err)
		}
		got, ok := floatOf(es[0])
		if !ok || math.Float64bits(got) != math.Float64bits(f) {
			t.Errorf("floatOf(floatLit(%v)) = %v, %v", f, got, ok)
		}
	}
	for _, s := range []string{`say "hi"`, `back\slash`, "tab\tand é"} {
		if got, ok := smt.Unquote(strLit(s, Pos{}).String()); !ok || got != s {
			t.Errorf("Unquote(strLit(%q)) = %q, %v", s, got, ok)
		}
	}
}
