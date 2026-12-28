package gen

import (
	"fmt"
	"go/ast"
	"go/token"
	"os"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"

	"github.com/pogo-p/pogo/internal/lifecycle/infer"
	"github.com/pogo-p/pogo/internal/term"
)

// The program's lines, as models and stories show them.

// source is where the program's files are and what they say.
type source struct {
	root    string               // of its module
	dir     string               // func main's
	lines   map[string][]string  // by file, of the packages whose code is translated
	selects map[token.Pos]string // each select with what it waits for
}

// at is pos in the file it is in, whatever a //line comment says.
func (g *gen) at(pos token.Pos) token.Position { return g.prog.Fset.PositionFor(pos, false) }

// place is pos's file and line. Of the program's module the file is as seen from its root, of others as it is imported.
func (g *gen) place(pos token.Pos) string {
	at := g.at(pos)
	name := at.Filename
	if in, ok := strings.CutPrefix(name, g.src.root+string(filepath.Separator)); ok {
		name = in
	} else if _, in, ok := strings.Cut(name, "/pkg/mod/"); ok {
		name = in
	} else if _, in, ok := strings.Cut(name, "/src/"); ok {
		name = in
	}
	return fmt.Sprintf("%s:%d", term.Line(filepath.ToSlash(name)), at.Line)
}

// read takes in what p's files say.
func (s *source) read(p *packages.Package) error {
	for _, f := range p.Syntax {
		name := p.Fset.PositionFor(f.Package, false).Filename
		text, err := os.ReadFile(name) //nolint:gosec // the program's own source
		if err != nil {
			return err
		}
		s.lines[name] = strings.Split(string(text), "\n")
		ast.Inspect(f, func(n ast.Node) bool {
			if sel, ok := n.(*ast.SelectStmt); ok {
				var on []string
				for _, c := range sel.Body.List {
					if comm := c.(*ast.CommClause).Comm; comm != nil {
						on = append(on, strings.Join(strings.Fields(string(text[p.Fset.PositionFor(comm.Pos(), false).Offset:p.Fset.PositionFor(comm.End(), false).Offset])), " "))
					} else {
						on = append(on, "default")
					}
				}
				s.selects[sel.Pos()] = "select { " + strings.Join(on, " | ") + " }"
			}
			return true
		})
	}
	return nil
}

const lineShown = 100 // of what is shown of a line

// words is what the program says at pos, "" for what isn't its own.
func (g *gen) words(pos token.Pos) string {
	at := g.at(pos)
	lines := g.src.lines[at.Filename]
	if at.Line < 1 || at.Line > len(lines) {
		return ""
	}
	s, ok := g.src.selects[pos]
	if !ok {
		s = strings.TrimSpace(lines[at.Line-1])
	}
	s = term.Line(s)
	if len(s) > lineShown {
		s = strings.ToValidUTF8(s[:lineShown], "") + "…"
	}
	return s
}

// shown is f's name as a goroutine's stack has it, with the package's name but for main's.
func (g *gen) shown(f *ssa.Function) string {
	first, rest, inner := strings.Cut(f.RelString(g.main.Pkg), "$")
	first = infer.Short(first)
	if inner {
		first += ".func" + strings.ReplaceAll(rest, "$", ".")
	}
	return first
}

// begin names what the goroutines started at s run.
func (g *gen) begin(s site) string {
	if s.f != nil {
		return g.shown(s.f)
	}
	name := "goroutine"
	g.c.each(s.i, func(f *ssa.Function) {
		if name == "goroutine" {
			name = g.shown(f)
		}
	})
	return name
}
