package gen

import (
	"slices"

	"golang.org/x/tools/go/ssa"
)

// justSet: ch is of a clock set right before at, a select. One that goes round for something else that is always ready sets
// it anew each time, and it never goes off.
func justSet(ch ssa.Value, at ssa.Instruction) bool {
	c := clock(ch)
	if _, ok := at.(*ssa.Select); !ok || c == nil || c.Block() != at.Block() {
		return false
	}
	is := at.Block().Instrs
	for _, i := range is[slices.Index(is, ssa.Instruction(c)):slices.Index(is, at)] {
		if i, ok := i.(ssa.CallInstruction); ok && builtin(i.Common()) == "" && !setsClock(i.Common()) && i.Common().Method == nil {
			return false
		}
	}
	return true
}

// clock is the call that set the clock ch is of, or nil.
func clock(ch ssa.Value) *ssa.Call {
	switch x := ch.(type) {
	case *ssa.Call:
		if x.Call.IsInvoke() && x.Call.Method.Name() == "Done" {
			return clock(x.Call.Value)
		}
		if setsClock(&x.Call) {
			return x
		}
	case *ssa.UnOp:
		if f, ok := x.X.(*ssa.FieldAddr); ok {
			return clock(f.X)
		}
	case *ssa.Extract:
		return clock(x.Tuple)
	}
	return nil
}

func setsClock(c *ssa.CallCommon) bool {
	f := c.StaticCallee()
	return f != nil && slices.Contains([]string{"time.After", "time.NewTimer", "context.WithTimeout", "context.WithDeadline"}, f.String())
}
