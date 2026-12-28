package gen

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// The comments that tell what the code can't show, on the line above.
const (
	saysReturns = "//pogo:returns" // the call or send comes back
	saysLeft    = "//pogo:left"    // the goroutine started may be cut off when main returns
	saysEntry   = "//pogo:entry"   // the library calls these methods of what it is given
)

func (g *gen) comments(p *packages.Package) {
	for _, f := range p.Syntax {
		for _, c := range f.Comments {
			for _, l := range c.List {
				switch word, rest, _ := strings.Cut(l.Text, " "); word {
				case saysEntry:
					g.entries = append(g.entries, &entry{at: p.Fset.PositionFor(l.Pos(), false), names: strings.Fields(rest)})
				case saysReturns, saysLeft:
					at := p.Fset.PositionFor(l.Pos(), false)
					if g.says[at.Filename] == nil {
						g.says[at.Filename] = map[int]string{}
					}
					g.says[at.Filename][at.Line] = word
				}
			}
		}
	}
}

// entry is a comment that names methods a library calls by reflection, of the object that the call below gives it.
type entry struct {
	at    token.Position
	names []string
}

// findEntries finds the call of each entry in the program's packages, and the methods.
func (g *gen) findEntries() error {
	if len(g.entries) == 0 {
		return nil
	}
	type line struct {
		file string
		n    int
	}
	calls := map[line][]ssa.CallInstruction{}
	for f := range ssautil.AllFunctions(g.prog) {
		if p := home(f); p == nil || !g.own[p.Pkg.Path()] {
			continue
		}
		for i := range callsIn(f) {
			at := g.at(i.Pos())
			calls[line{at.Filename, at.Line}] = append(calls[line{at.Filename, at.Line}], i)
		}
	}
	g.enters = map[ssa.Value][]*ssa.Function{}
	for _, e := range g.entries {
		if len(e.names) == 0 {
			return fmt.Errorf("%s:%d: %s: name the methods that the library calls", e.at.Filename, e.at.Line, saysEntry)
		}
		var given []ssa.Value
		for _, i := range calls[line{e.at.Filename, e.at.Line + 1}] {
			if g.hasBody(g.callee(i.Common())) {
				continue
			}
			for _, a := range i.Common().Args {
				given = append(append(given, elems(a)...), a)
			}
		}
		for _, name := range e.names {
			found := false
			for _, v := range given {
				if m, ok := v.(*ssa.MakeInterface); ok {
					if f := g.methodOf(m.X.Type(), name); f != nil {
						g.enters[m], found = union(g.enters[m], f), true
					}
				}
			}
			if !found {
				return fmt.Errorf("%s:%d: %s: no call of a library on the next line is given an object that is known to have a method %s",
					e.at.Filename, e.at.Line, saysEntry, name)
			}
		}
	}
	return nil
}

// methodOf is the program's method of that name of the type t, or nil.
func (g *gen) methodOf(t types.Type, name string) *ssa.Function {
	if !token.IsExported(name) {
		return nil
	}
	if s := g.prog.MethodSets.MethodSet(t).Lookup(nil, name); s != nil {
		if f := g.prog.MethodValue(s); g.hasBody(f) {
			return f
		}
	}
	return nil
}

// toldSend: the program says that there is room for what ins sends.
func (g *gen) toldSend(ins ssa.Instruction) bool {
	s, ok := ins.(*ssa.Send)
	return ok && g.told(s.Pos(), saysReturns)
}

// told: the comment is on the line above pos.
func (g *gen) told(pos token.Pos, word string) bool {
	if len(g.says) == 0 {
		return false
	}
	at := g.at(pos)
	return g.says[at.Filename][at.Line-1] == word
}
