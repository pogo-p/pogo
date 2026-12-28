package p_test

import (
	"cmp"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// pqueue ports the PriorityQueue tutorial's C# tPriorityQueue: elements in insertion order with priorities.
type pqueue struct{ elems []pqElem }

type pqElem struct {
	v        p.Value
	priority int64
}

func (q *pqueue) Clone() p.ForeignValue {
	return &pqueue{slices.Clone(q.elems)} // elements are immutable P values
}

func (q *pqueue) Equal(o p.ForeignValue) bool {
	r, ok := o.(*pqueue)
	return ok && slices.EqualFunc(q.elems, r.elems, func(a, b pqElem) bool { return a.priority == b.priority && p.Equal(a.v, b.v) })
}

func (q *pqueue) Key() string { return q.String() }

func (q *pqueue) String() string {
	parts := make([]string, len(q.elems))
	for i, e := range q.elems {
		parts[i] = e.v.String() + "@" + p.IntV(e.priority).String()
	}
	return "pq[" + strings.Join(parts, " ") + "]"
}

func queue(v p.Value) *pqueue { return v.(p.ForeignV).X.(*pqueue) }

func pqValue(q *pqueue) p.ForeignV { return p.ForeignV{Type: "tPriorityQueue", X: q} }

// registerPriorityQueue implements the tutorial's foreign functions, as PForeign/*.cs does.
func registerPriorityQueue(prog *p.Program) {
	add := func(_ *p.Call, args []p.Value) p.Value {
		q := queue(args[0])
		q.elems = append(q.elems, pqElem{args[1], int64(args[2].(p.IntV))})
		return pqValue(q)
	}
	prog.Foreign("CreatePriorityQueue", func(c *p.Call, _ []p.Value) p.Value {
		c.Log("Creating Priority Queue!")
		return pqValue(&pqueue{})
	})
	prog.Foreign("AddElement", add)
	prog.Foreign("Client.AddIntToQueue", add)
	prog.Foreign("ChooseElement", func(c *p.Call, args []p.Value) p.Value {
		q := queue(args[0])
		return q.elems[c.Choose(len(q.elems))].v
	})
	prog.Foreign("RemoveElement", func(_ *p.Call, args []p.Value) p.Value {
		q := queue(args[0])
		i := slices.IndexFunc(q.elems, func(e pqElem) bool {
			return e.priority == slices.MinFunc(q.elems, func(a, b pqElem) int { return cmp.Compare(a.priority, b.priority) }).priority
		})
		e := q.elems[i]
		q.elems = slices.Delete(q.elems, i, i+1)
		return &p.TupleV{Names: []string{"element", "queue"}, Elems: []p.Value{e.v, pqValue(q)}}
	})
	prog.Foreign("CountElement", func(_ *p.Call, args []p.Value) p.Value { return p.IntV(len(queue(args[0]).elems)) })
}

// TestForeign runs the PriorityQueue tutorial with Go implementations of its foreign functions, in both searches.
func TestForeign(t *testing.T) {
	prog, err := pload.Load([]string{filepath.Join(testdataRoot, "pogo/tutorial/PriorityQueue")}, nil)
	if err != nil {
		t.Fatal(err)
	}
	if got := prog.Unimplemented(); len(got) != 6 {
		t.Fatalf("unimplemented %v, want the tutorial's 6 foreign functions", got)
	}
	registerPriorityQueue(prog)
	if got := prog.Unimplemented(); len(got) != 0 {
		t.Fatalf("still unimplemented: %v", got)
	}
	tc := prog.Test("tcCheck_PriorityQueue")
	for _, o := range []p.Options{{Schedules: 100, Workers: 2}, {Exhaustive: true, Workers: 2}} {
		if r := prog.Check(t.Context(), tc, o); r.Bug != nil || o.Exhaustive && !r.Complete {
			t.Fatalf("%+v: bug %v, complete %v", o, r.Bug, r.Complete)
		}
	}
}

// TestForeignHandler: a foreign function may be a handler, given the event's payload.
func TestForeignHandler(t *testing.T) {
	prog, err := parse(t, `event eGo: int; event eDone;
machine Main {
  fun Begin(); fun Take(n: int);
  start state S { entry Begin; on null goto T; }
  state T { entry { send this, eGo, 7; } on eGo do Take; exit Begin; on eDone goto S with Begin; }
}`)
	if err != nil {
		t.Fatal(err)
	}
	var begun, took int
	prog.Foreign("Main.Begin", func(*p.Call, []p.Value) p.Value { begun++; return nil })
	prog.Foreign("Main.Take", func(_ *p.Call, args []p.Value) p.Value { took += int(args[0].(p.IntV)); return nil })
	if r := prog.Check(t.Context(), prog.DefaultTest(), p.Options{Schedules: 1, Workers: 1}); r.Bug != nil || begun != 1 || took != 7 {
		t.Errorf("begun %d times, took %d: %+v", begun, took, r.Bug)
	}
}
