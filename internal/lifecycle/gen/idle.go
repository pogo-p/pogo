package gen

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Waits that surely end and change nothing are left out unless the program asks how they ended: whatever others do during
// one they can do at the next.

// idle: the select waits for no longer than a clock, and takes nothing from anybody.
func idle(i *ssa.Select) bool {
	sure := !i.Blocking
	for _, s := range i.States {
		switch {
		case s.Dir != types.RecvOnly:
			return false
		case fromClock(s.Chan):
			sure = true
		case !isDone(s.Chan):
			return false
		}
	}
	return sure
}

func fromClock(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	return ok && c.Call.StaticCallee() != nil && c.Call.StaticCallee().String() == "time.After"
}

func isDone(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	return ok && c.Call.IsInvoke() && c.Call.Method.Name() == "Done" && isContext(c.Call.Value.Type())
}

// endsUnheard: v is a context's cancel function, and nobody in the model listens to that context; or does nothing there.
func (n *needs) endsUnheard(v ssa.Value, seen map[ssa.Value]bool) bool {
	if seen[v] {
		return true
	}
	seen[v] = true
	switch x := v.(type) {
	case *ssa.Extract:
		c, ok := x.Tuple.(*ssa.Call)
		if !ok || c.Call.StaticCallee() == nil {
			return false
		}
		return slices.Contains([]string{"context.WithCancel", "context.WithTimeout", "context.WithDeadline"}, c.Call.StaticCallee().String()) && !n.parts[part{c, 0}]
	case *ssa.Phi:
		return !slices.ContainsFunc(x.Edges, func(e ssa.Value) bool { return !n.endsUnheard(e, seen) })
	case *ssa.ChangeType:
		return n.endsUnheard(x.X, seen)
	case *ssa.Function:
		return n.idle(x)
	case *ssa.MakeClosure:
		return n.idle(x.Fn.(*ssa.Function))
	}
	return false
}

// idle: f does nothing others can tell. Of a library's function that isn't known: it may call what the library was given.
func (n *needs) idle(f *ssa.Function) bool {
	f = n.g.swap(f)
	return n.g.hasBody(f) && !n.alive[f]
}

// makes: all the call does is make what it returns.
func makes(cc *ssa.CallCommon) bool {
	f := cc.StaticCallee()
	return f != nil && slices.Contains([]string{
		"context.Background", "context.TODO", "context.WithCancel", "context.WithTimeout", "context.WithDeadline",
		"context.WithCancelCause", "context.WithTimeoutCause", "context.WithDeadlineCause", "context.WithoutCancel", "context.WithValue",
		"time.After", "time.Tick", "time.NewTicker", "time.NewTimer",
	}, f.String())
}
