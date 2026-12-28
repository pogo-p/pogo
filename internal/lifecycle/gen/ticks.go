package gen

import (
	"go/constant"
	"go/token"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// What a loop asks of the clock turns out one way only: time goes on.

// ticks is whether v, asked for anew each round, grows (1) or falls (-1) with time, or is the same (0); not ok if nobody knows.
func (s *sames) ticks(v ssa.Value, h *here) (way int, ok bool) {
	if s.same(v, h, map[ssa.Value]bool{}) {
		return 0, true
	}
	switch x := v.(type) {
	case *ssa.Convert:
		return s.ticks(x.X, h)
	case *ssa.ChangeType:
		return s.ticks(x.X, h)
	case *ssa.BinOp:
		switch x.Op {
		case token.ADD:
			a, ok1 := s.ticks(x.X, h)
			b, ok2 := s.ticks(x.Y, h)
			return max(-1, min(1, a+b)), ok1 && ok2 && a+b != 0
		case token.SUB:
			return s.apart(x.X, x.Y, h)
		case token.MUL, token.QUO:
			if c, k := x.Y.(*ssa.Const); k && c.Value != nil && c.Value.Kind() != constant.String {
				a, ok := s.ticks(x.X, h)
				return a * constant.Sign(c.Value), ok
			}
		default:
		}
	case *ssa.Call:
		pkg, name := called(&x.Call)
		if pkg != "time" || x.Call.IsInvoke() {
			return 0, false
		}
		a := x.Call.Args
		switch name {
		case "Now":
			return 1, true
		case "Since":
			d, ok := s.ticks(a[0], h)
			return 1, ok && d <= 0
		case "Until":
			d, ok := s.ticks(a[0], h)
			return -1, ok && d <= 0
		case "Sub", "Compare":
			return s.apart(a[0], a[1], h)
		case "Add", "AddDate":
			for _, by := range a[1:] {
				if !s.same(by, h, map[ssa.Value]bool{}) {
					return 0, false
				}
			}
			return s.ticks(a[0], h)
		case "UTC", "Local", "In", "Round", "Truncate", "Unix", "UnixMilli", "UnixMicro", "UnixNano",
			"Hours", "Minutes", "Seconds", "Milliseconds", "Microseconds", "Nanoseconds":
			return s.ticks(a[0], h)
		}
	}
	return 0, false
}

// apart is how a - b goes.
func (s *sames) apart(a, b ssa.Value, h *here) (way int, ok bool) {
	x, ok1 := s.ticks(a, h)
	y, ok2 := s.ticks(b, h)
	return max(-1, min(1, x-y)), ok1 && ok2 && x != y
}

// inTheEnd is what the clock makes of v some time and for good.
func (s *sames) inTheEnd(v ssa.Value, h *here) (is, ok bool) {
	d, op := 0, token.GTR
	switch x := v.(type) {
	case *ssa.UnOp:
		if x.Op == token.NOT {
			is, ok = s.inTheEnd(x.X, h)
			return !is, ok
		}
		return false, false
	case *ssa.BinOp:
		d, ok = s.apart(x.X, x.Y, h)
		op = x.Op
	case *ssa.Call:
		pkg, name := called(&x.Call)
		if pkg != "time" || !slices.Contains([]string{"After", "Before", "Equal"}, name) || len(x.Call.Args) != 2 {
			return false, false
		}
		d, ok = s.apart(x.Call.Args[0], x.Call.Args[1], h)
		op = map[string]token.Token{"After": token.GTR, "Before": token.LSS, "Equal": token.EQL}[name]
	}
	if !ok {
		return false, false
	}
	switch op {
	case token.GTR, token.GEQ:
		return d > 0, true
	case token.LSS, token.LEQ:
		return d < 0, true
	case token.EQL, token.NEQ:
		return op == token.NEQ, true
	default:
		return false, false
	}
}
