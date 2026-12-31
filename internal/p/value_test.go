package p

import (
	"math"
	"math/rand/v2"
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

// sameKey, which finds a key in a list, agrees with mapKey, which finds it in an index.
func TestSameKey(t *testing.T) {
	e, set := &EnumDecl{Name: "E", Elems: []string{"A", "B"}}, func(vs ...Value) *SetV {
		s := &SetV{}
		for _, v := range vs {
			s.Add(v)
		}
		return s
	}
	many, back := &MapV{}, &MapV{}
	for i := range 2 * fewKeys {
		many.Put(IntV(i), StrV("v"))
		back.Put(IntV(2*fewKeys-1-i), StrV("v"))
	}
	scalars := []Value{Null, IntV(1), IntV(2), BoolV(true), BoolV(false), StrV("1"), StrV("halt"), EventV("halt"), MachineV{ID: 1, Name: "M"},
		MachineV{ID: 1, Name: "N"}, MachineV{ID: 2, Name: "M"}, EnumV{e, 0}, EnumV{e, 1}, FloatV(0), FloatV(math.Copysign(0, -1)), FloatV(1),
		FloatV(math.NaN())}
	vs := slices.Concat(scalars, []Value{&SeqV{}, &SetV{}, &MapV{}, tup(), many, back, set(IntV(1), IntV(2)), set(IntV(2), IntV(1)), set(IntV(1))})
	for _, v := range scalars {
		vs = append(vs, tup(v), tup(v), tup(v, v), &TupleV{Names: []string{"a"}, Elems: []Value{v}}, &TupleV{Names: []string{"b"}, Elems: []Value{v}},
			&SeqV{Elems: []Value{v}}, tup(set(v, IntV(7))), tup(set(IntV(7), v)))
	}
	for _, a := range vs {
		for _, b := range vs {
			if got, want := sameKey(a, b), mapKey(a) == mapKey(b); got != want {
				t.Errorf("sameKey(%T %v, %T %v) = %v, but their keys say %v", a, a, b, b, got, want)
			}
		}
	}
}

// A set or map is the same whether it finds its keys in a list or, past fewKeys, in an index.
func TestKeysListedOrIndexed(t *testing.T) {
	rng := rand.New(rand.NewPCG(1, 2)) //nolint:gosec // a test's keys
	m, keys, vals := &MapV{}, []Value{}, []Value{}
	for i := range 20000 {
		n := rng.IntN(3 * fewKeys)
		if i%1000 < 500 { // shrink below fewKeys again
			n = rng.IntN(fewKeys)
		}
		k := tup(IntV(n))
		find := func() int { return slices.IndexFunc(keys, func(o Value) bool { return Equal(o, k) }) }
		at := find()
		switch rng.IntN(5) {
		case 0, 1:
			if m.Put(k, IntV(i)); at < 0 {
				keys, vals = append(keys, k), append(vals, IntV(i))
			} else {
				vals[at] = IntV(i)
			}
		case 2, 3:
			if m.Remove(k); at >= 0 {
				keys, vals = slices.Delete(keys, at, at+1), slices.Delete(vals, at, at+1)
			}
		default:
			m = mutable(Copy(m)).(*MapV)
		}
		if !slices.EqualFunc(m.Keys(), keys, Equal) || !slices.Equal(m.Vals(), vals) {
			t.Fatalf("step %d: %v, not %v to %v", i, m, keys, vals)
		}
		if at = find(); at >= 0 {
			if v, ok := m.Get(k); !ok || v != vals[at] {
				t.Fatalf("step %d: %v at %v is %v, %v", i, m, k, v, ok)
			}
		} else if _, ok := m.Get(k); ok {
			t.Fatalf("step %d: %v has %v", i, m, k)
		}
		if len(m.idx) != len(keys) && (m.idx != nil || len(keys) > fewKeys) {
			t.Fatalf("step %d: %d keys, %d in the index", i, len(keys), len(m.idx))
		}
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
