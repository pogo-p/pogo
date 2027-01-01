package p

import (
	"encoding/binary"
	"errors"
	"go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"
)

type foreignTest struct{ k string }

func (f foreignTest) Clone() ForeignValue       { return f }
func (f foreignTest) Equal(o ForeignValue) bool { return f == o }
func (f foreignTest) Key() string               { return f.k }
func (f foreignTest) String() string            { return f.k }

// frontierState is a state holding every kind of value.
func frontierState() *xstate {
	enum, s1, s2 := &EnumDecl{Name: "E"}, &StateDecl{Name: "A"}, &StateDecl{Name: "B"}
	set, m := &SetV{}, &MapV{}
	set.Add(StrV("z"))
	set.Add(StrV("a"))
	m.Put(&TupleV{Elems: []Value{IntV(1), BoolV(true)}}, set)
	m.Put(&TupleV{Elems: []Value{IntV(-1), BoolV(false)}}, Null)
	vals := []Value{IntV(-1 << 63), FloatV(0.5), StrV(""), EventV("e"), MachineV{2, "M"}, EnumV{enum, 3},
		ForeignV{"T", foreignTest{"f"}}, &TupleV{Names: []string{"x", "y"}, Elems: []Value{m, Null}},
		&SeqV{Elems: []Value{nil, StrV("\x00long\xff")}}, &SeqV{}}
	hs := make([]uint64, len(vals))
	for i, v := range vals {
		if flag(v) != nil { // the only hashes kept
			hs[i] = uint64(i)<<60 | 7
		}
	}
	msg, other := message{to: 2, ev: event{"e", m}, n: 4}, message{to: 1, ev: event{"e", IntV(3)}, n: 5}
	caller := &frame{code: &code{id: 1}, pc: 300, to: -1, locals: []Value{nil, m},
		iters: []eachOf{{elems: []Value{IntV(5), IntV(5)}, set: true}, {elems: []Value{MachineV{1, "M"}}}}} // values may repeat
	wait := waiting{[]*frame{caller, {code: &code{id: 2}, to: 1}}, crossing{passing, s2, IntV(4), &FunDecl{Name: "f"}}}
	return &xstate{ms: []xmachine{{s1, vals, hs, wait}, {state: s2, wait: waiting{frames: []*frame{caller}}}},
		sent: []message{msg, {1, event{"halt", Null}, -1}}, flying: []message{other, msg}, flown: []int{1},
		pending: map[int]goingTo{1: {s2, IntV(7)}, 2: {s1, nil}}, count: 9,
		order: arrivals{events: []string{"e"}, before: [][]int64{nil, {5}}, known: [][]int64{{5, 4}, nil}, since: [][]int64{nil, {4}}}}
}

// TestStateCodec: a state reads back as it was written, by another worker too, into a state read before.
func TestStateCodec(t *testing.T) {
	t.Parallel()
	want := frontierState()
	refs := &stateRefs{ids: map[any]uint64{}}
	w, r := newStateCodec(refs), newStateCodec(refs)
	w.ordered, r.ordered = want.order.events, want.order.events
	small := &xstate{ms: []xmachine{{state: want.ms[1].state}, {state: want.ms[0].state}}}
	got := &xstate{}
	for _, st := range []*xstate{small, want, small, want} { // the scratch grows, then shrinks, then grows
		r.state(got, w.append(nil, st)[4:], len(st.ms))
	}
	got.vals, got.hs = nil, nil
	want.flown = nil                                              // the decoded state has sent in full
	want.ms[1].vals, want.ms[1].hs = got.ms[1].vals, got.ms[1].hs // empty either way
	if !reflect.DeepEqual(got, want) {
		t.Errorf("read back\n%+v\nwant\n%+v", got, want)
	}
}

// TestStateCodecKinds: frontierState holds every kind of Value a state can, so TestStateCodec encodes each.
func TestStateCodecKinds(t *testing.T) {
	t.Parallel()
	notInStates := map[string]bool{"labelV": true, "totalV": true, "unknownV": true} // a proof's, the solver search's and a closed run's own
	fset := gotoken.NewFileSet()
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	held := map[string]bool{}
	var walk func(v Value)
	walk = func(v Value) {
		if v == nil {
			return
		}
		held[reflect.Indirect(reflect.ValueOf(v)).Type().Name()] = true
		switch v := v.(type) {
		case *TupleV:
			for _, e := range v.Elems {
				walk(e)
			}
		case *SeqV:
			for _, e := range v.Elems {
				walk(e)
			}
		case *SetV:
			for _, e := range v.keys {
				walk(e)
			}
		case *MapV:
			for _, e := range slices.Concat(v.keys, v.vals) {
				walk(e)
			}
		}
	}
	st := frontierState()
	for _, m := range st.ms {
		for _, v := range m.vals {
			walk(v)
		}
	}
	for _, name := range files {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		f, err := goparser.ParseFile(fset, name, nil, goparser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		for _, d := range f.Decls {
			fn, ok := d.(*ast.FuncDecl)
			if !ok || fn.Recv == nil || fn.Name.Name != "value" || fn.Type.Params.NumFields() > 0 || fn.Type.Results != nil {
				continue
			}
			typ := fn.Recv.List[0].Type
			if star, ok := typ.(*ast.StarExpr); ok {
				typ = star.X
			}
			if kind := typ.(*ast.Ident).Name; !held[kind] && !notInStates[kind] { //nolint:forcetypeassert // a receiver
				t.Errorf("%s: a Value kind frontierState doesn't hold; add one, and its encoding", kind)
			}
		}
	}
}

// TestLevel: a level gives back each state once, by worker then as found, whether its blocks are in memory, in its
// file, or kept from a file that can't be written.
func TestLevel(t *testing.T) {
	t.Parallel()
	state := func(c string, size int) []byte {
		return append(binary.LittleEndian.AppendUint32(nil, uint32(size)), strings.Repeat(c, size)...) //nolint:gosec // small
	}
	for _, tc := range []struct {
		name         string
		size         int
		err          error
		filed, spare bool
	}{
		{"small blocks", 1, nil, false, false},
		{"full blocks", blockSize, nil, true, true},
		{"no file", blockSize, errors.New("disk full"), false, false},
	} {
		l := &level{err: tc.err}
		if spare := l.put(block{worker: 1, first: 0, n: 1, data: state("c", tc.size)}); (spare != nil) != tc.spare {
			t.Errorf("%s: buffer given back %v, want %v", tc.name, spare != nil, tc.spare)
		}
		l.put(block{worker: 0, first: 0, n: 2, data: append(state("a", tc.size), state("b", tc.size)...)})
		l.put(block{worker: 1, first: 1, n: 1, data: state("d", 1)}) // the worker's last block, part full
		l.put(block{worker: 2})
		l.seal([]int{10, 12, 14})
		got := ""
		for want := 10; ; want++ {
			node, enc, ok, err := l.take()
			if err != nil {
				t.Fatal(err)
			}
			if !ok {
				break
			}
			if size := map[bool]int{true: 1, false: tc.size}[want == 13]; node != want || len(enc) != size {
				t.Errorf("%s: node %d of %d bytes, want %d of %d", tc.name, node, len(enc), want, size)
			}
			got += string(enc[:1])
		}
		if got != "abcd" || l.n != 4 || (l.f != nil) != tc.filed {
			t.Errorf("%s: states %q of %d, in a file %v", tc.name, got, l.n, l.f != nil)
		}
		if why := l.unwritten(); (why != "") != (tc.err != nil) {
			t.Errorf("%s: unwritten %q", tc.name, why)
		}
		l.close()
		if l.f != nil {
			if _, err := os.Stat(l.f.Name()); err == nil {
				t.Errorf("%s: left %s behind", tc.name, l.f.Name())
			}
		}
	}
}

// TestVerifySpilledSearch: the search covers the same states, and finds as short a trace, when each state is larger
// than a block, so every one goes through the file, as when they are small and none does.
func TestVerifySpilledSearch(t *testing.T) {
	t.Parallel()
	const prog = `
type tMsg = (from: machine, n: int);
event e: tMsg;
machine M {
    var seen: set[int];
    var last: map[machine, tMsg];
    var pad: seq[int];
    start state A {
        entry {
            while (sizeof(pad) < PAD) { pad += (sizeof(pad), 2000000000); }
            send this, e, (from = this, n = 0);
        }
        on e do (m: tMsg) {
            seen += (m.n);
            last[m.from] = m;
            if (m.n < 3) { if ($) { send this, e, (from = this, n = m.n + 1); } else { send this, e, (from = this, n = m.n + 2); } }
        }
    }
}
init-condition forall (m: M) :: m.seen == default(set[int]) && m.last == default(map[machine, tMsg]) && m.pad == default(seq[int]);
Theorem T { invariant bound: forall (m: M) :: !(BOUND in m.seen); }
Proof { prove T; }
`
	for _, bound := range []string{"9", "4"} { // never reached: the world is covered; reached: a trace
		var explored, steps []int
		for _, pad := range []string{"1", "50000"} { // at 6 bytes each, 300 KB
			pr, err := Parse(Source{Name: "spill.p", Text: strings.NewReplacer("BOUND", bound, "PAD", pad).Replace(prog)})
			if err != nil {
				t.Fatal(err)
			}
			res, err := pr.Verify(t.Context(), VerifyOptions{Workers: 2, Timeout: 5 * time.Second, Machines: 2, Depth: 1, Messages: 1,
				SearchTimeout: time.Minute, Explore: 100000, Strategy: StrategySearch})
			if err != nil {
				t.Fatal(err)
			}
			found := len(res.Counterexamples) > 0
			if found != (bound == "4") || !found && !res.Search.Exhausted {
				t.Fatalf("bound %s, pad %s: counterexamples %d, unexplored %q", bound, pad, len(res.Counterexamples), res.Search.Unexplored)
			}
			if found {
				steps = append(steps, len(res.Counterexamples[0].Steps))
			} else {
				explored = append(explored, res.Search.Explored)
			}
		}
		t.Logf("bound %s: explored %v, steps %v", bound, explored, steps)
		for _, n := range [][]int{explored, steps} {
			if len(n) == 2 && n[0] != n[1] {
				t.Errorf("bound %s: in memory and on disk differ: explored %v, steps %v", bound, explored, steps)
			}
		}
	}
}
