package gen

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A channel the library is given may be sent to, received from or closed by it any time, as one that it made.

// lent are the values and places whose channels the library gets.
func (n *needs) lent() (out []any) {
	var add func(t types.Type, k any, deep int)
	add = func(t types.Type, k any, deep int) {
		if deep > 4 {
			return
		}
		switch u := under(t).(type) {
		case *types.Chan:
			out = append(out, n.root(k))
			add(u.Elem(), sentOn{n.id(u.Elem())}, deep+1)
		case *types.Slice:
			add(u.Elem(), elemOf{n.id(u.Elem())}, deep+1)
		case *types.Array:
			add(u.Elem(), elemOf{n.id(u.Elem())}, deep+1)
		case *types.Map:
			add(u.Elem(), valOf{n.id(u)}, deep+1)
		case *types.Pointer:
			add(u.Elem(), at{n.id(u.Elem())}, deep+1)
		}
	}
	n.shared(func(of types.Type, k any, t types.Type) {
		if of == nil || n.theirs(of) {
			add(t, k, 0)
		}
	})
	for _, f := range n.c.all {
		for i := range callsIn(f) {
			if !n.c.of(i).outside {
				continue
			}
			for _, t := range n.targets(i) {
				add(t.v.Type(), n.key(t.v), 0)
			}
			for _, h := range n.canCall(i) {
				for j := range h.Signature.Results().Len() {
					add(h.Signature.Results().At(j).Type(), result{h, j}, 0)
				}
			}
		}
	}
	return out
}

// lend finds the channels the library gets, of the ways they all go.
func (n *needs) lend(ways []way) (lent []any) {
	n.away = map[*ssa.MakeChan]bool{}
	from := map[any][]any{}
	for _, w := range ways {
		from[w.to] = append(from[w.to], w.from)
	}
	todo, seen := n.lent(), map[any]bool{}
	for ; len(todo) > 0; todo = todo[1:] {
		k := todo[0]
		if k == (at{0}) || seen[k] {
			continue
		}
		seen[k] = true
		lent = append(lent, k)
		if m, ok := k.(*ssa.MakeChan); ok {
			n.away[m] = true
		}
		todo = append(todo, from[k]...)
	}
	return lent
}

// waitsTheirs: ins waits for a channel a library has, and for none that a context ends.
func (n *needs) waitsTheirs(ins ssa.Instruction) (yes bool) {
	is := func(ch ssa.Value) bool { return n.chanKind(ch) == 0 }
	switch i := ins.(type) {
	case *ssa.Send:
		return is(i.Chan)
	case *ssa.UnOp:
		return i.Op == token.ARROW && is(i.X)
	case *ssa.Select:
		for _, s := range i.States {
			if isDone(s.Chan) {
				return false
			}
			yes = yes || is(s.Chan)
		}
		return yes && i.Blocking
	}
	return false
}

// lentLock: the library is given a lock, or something else of package sync to wait for.
func (n *needs) lentLock(i ssa.CallInstruction) bool {
	if !n.c.of(i).outside {
		return false
	}
	for _, t := range n.targets(i) {
		_, ptr := under(t.v.Type()).(*types.Pointer)
		if ptr && slices.Contains([]string{"Mutex", "RWMutex", "WaitGroup", "Cond", "Once"}, n.syncType(t.v.Type())) {
			return true
		}
	}
	return false
}
