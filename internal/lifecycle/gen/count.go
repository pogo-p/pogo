package gen

import (
	"fmt"
	"go/constant"
	"go/token"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// bounds are the numbers a loop's variable is compared with: past them all, how large it is matters no more.
type bounds struct {
	most  int         // the largest constant, -1 if there is none
	with  []ssa.Value // the others
	other bool        // it is used for more than that
}

func (n *needs) bounds(p *ssa.Phi) bounds {
	b := bounds{most: -1}
	seen := map[ssa.Value]bool{}
	var look func(v ssa.Value)
	look = func(v ssa.Value) {
		if seen[v] {
			return
		}
		seen[v] = true
		for _, r := range *v.Referrers() {
			val, isVal := r.(ssa.Value)
			if !n.kept(r) && (!isVal || !n.vals[val]) {
				continue
			}
			switch i := r.(type) {
			case *ssa.DebugRef, *ssa.Index, *ssa.IndexAddr:
			case *ssa.Phi:
				b.other = b.other || i != p
			case *ssa.Convert, *ssa.ChangeType:
				if isInt(val.Type()) {
					look(val)
				} else {
					b.other = true
				}
			case *ssa.BinOp:
				if k, _ := n.vague(i); k != nil {
					continue
				}
				with := i.X
				if with == v {
					with = i.Y
				}
				c, isConst := with.(*ssa.Const)
				switch i.Op {
				case token.LSS, token.LEQ, token.GTR, token.GEQ, token.EQL, token.NEQ:
					if !isConst {
						b.with = append(b.with, with)
					} else if c.Value != nil && c.Int64() <= 100 {
						b.most = max(b.most, int(c.Int64()))
					}
				case token.ADD, token.SUB:
					if isConst && i.X == v {
						look(i)
					} else {
						b.other = true
					}
				default:
					b.other = true
				}
			default:
				b.other = true
			}
		}
	}
	look(p)
	b.with = slices.Compact(b.with)
	if len(b.with) > 2 {
		b.with, b.other = b.with[:2], true
	}
	return b
}

// goesUp: each round makes p larger by a constant.
func goesUp(p *ssa.Phi) bool {
	for i, e := range p.Edges {
		if !p.Block().Dominates(p.Block().Preds[i]) {
			continue
		}
		s, ok := e.(*ssa.BinOp)
		if !ok || s.Op != token.ADD || s.X != p {
			return false
		}
		if c, ok := s.Y.(*ssa.Const); !ok || c.Value == nil || c.Value.Kind() != constant.Int || constant.Sign(c.Value) <= 0 {
			return false
		}
	}
	return true
}

// widened is what the variable p of a loop is from the next round on, where it would be v.
func (w *writer) widened(p *ssa.Phi, v string) string {
	if !goesUp(p) {
		return v
	}
	b := w.n.bounds(p)
	with := []string{"num(-1000)", "num(-1000)"}
	for i, x := range b.with {
		with[i] = w.v(x)
	}
	return fmt.Sprintf("wide(%s, %d, %v, %s, %s, %d)", v, b.most, b.other, with[0], with[1], w.n.dims[rounds{p}])
}

// counted: the loop that starts at h surely goes round only so many times.
func (w *writer) counted(h *ssa.BasicBlock) bool {
	fl := w.n.flow[w.x.f]
	for _, b := range w.x.f.Blocks {
		if fl.turns[b.Index] && h.Dominates(b) && b.Dominates(w.b) && fl.level[b.Index] == fl.level[h.Index] {
			return true
		}
	}
	return false
}

// fewRounds: p counts the rounds of a loop, up to 3 at most.
func fewRounds(p *ssa.Phi) bool {
	if !isInt(p.Type()) || !goesUp(p) {
		return false
	}
	few := false
	compared := func(v ssa.Value) bool {
		for _, r := range *v.Referrers() {
			b, ok := r.(*ssa.BinOp)
			if !ok || b.X != v && b.Y != v {
				continue
			}
			switch b.Op {
			case token.LSS, token.LEQ, token.GTR, token.GEQ, token.EQL, token.NEQ:
				c, ok := b.Y.(*ssa.Const)
				if !ok || c.Value == nil || c.Int64() > 3 {
					return false
				}
				few = true
			default:
			}
		}
		return true
	}
	if !compared(p) {
		return false
	}
	for i, e := range p.Edges {
		if p.Block().Dominates(p.Block().Preds[i]) && !compared(e) {
			return false
		}
	}
	return few
}
