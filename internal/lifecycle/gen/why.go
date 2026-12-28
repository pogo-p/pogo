package gen

import (
	"fmt"
	"go/token"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Why lists what the model keeps of the program's data and branches, to see what makes it big.
func (g *gen) why() []string {
	var out []string
	for k := range g.n.places {
		out = append(out, "place "+g.n.describe(k))
	}
	for b := range g.n.branch {
		pos := token.NoPos
		for _, i := range slices.Backward(b.Instrs) {
			if pos = i.Pos(); pos.IsValid() {
				break
			}
		}
		out = append(out, fmt.Sprintf("branch %s in %s: %s", g.prog.Fset.Position(pos), b.Parent(), strings.TrimSpace(b.Instrs[len(b.Instrs)-1].(*ssa.If).Cond.String())))
	}
	for f, i := range g.n.because {
		out = append(out, fmt.Sprintf("in it %s for %s: %s", f, g.prog.Fset.Position(i.Pos()), i))
	}
	slices.Sort(out)
	return out
}
