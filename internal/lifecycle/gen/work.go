package gen

import (
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Lost work: main returns while a goroutine still has a call outside to make, or is in the middle of one, that the stop signal
// doesn't end. The model for it has those calls as waits, and the others go on once main has returned.

// Workers is the program with that asked of it, and not whether it ends.
func (p *Program) Workers() *Program {
	w := *p
	g := *p.g
	g.work, g.ground = true, &ground{}
	w.g = &g
	return &w
}

// isWork: a function outside does something that is lost when the process ends before it; closing isn't.
func (g *gen) isWork(pkg, name string) bool {
	return (g.foreign(pkg) || pkg == "database/sql") && !strings.HasPrefix(pkg, "go.opentelemetry.io/") &&
		!slices.Contains([]string{"Close", "Stop", "Shutdown", "Cancel"}, name)
}

// jobs stand for the work outside that i does. Of a call that takes no context only database/sql is known to do some.
func (n *needs) jobs(i ssa.CallInstruction) (out []stand) {
	if !n.g.work || isLib(i.Parent()) || !n.c.of(i).outside {
		return nil
	}
	lib := n.g.libs["context"]
	for _, a := range i.Common().Args {
		if isContext(a.Type()) {
			out = append(out, stand{lib.Func("Work"), a})
		} else if h := n.g.libs["http"]; h != nil && a.Type().String() == "*net/http.Request" {
			out = append(out, stand{h.Func("Work"), a})
		}
	}
	if pkg, _ := called(i.Common()); len(out) == 0 && pkg == "database/sql" {
		out = append(out, stand{lib.Func("AnyWork"), nil})
	}
	if len(out) == 0 || !n.isWork(i.Common()) {
		return nil
	}
	return out
}

// isWork: the call may be of such a function. An interface of the program's own may hold a value of a library's type.
func (n *needs) isWork(cc *ssa.CallCommon) bool {
	pkg, name := called(cc)
	if !n.g.own[pkg] {
		return n.g.isWork(pkg, name)
	}
	if !cc.IsInvoke() {
		return false
	}
	it := under(cc.Value.Type()).(*types.Interface)
	return slices.ContainsFunc(n.c.boxed, func(t types.Type) bool {
		f := n.g.method(t, it, cc.Method)
		return f != nil && !n.g.hasBody(f) && home(f) != nil && n.g.isWork(home(f).Pkg.Path(), coreName(f))
	})
}

// doers are lib's functions that do the jobs.
func (g *gen) doers() []*ssa.Function {
	if !g.work {
		return nil
	}
	out := []*ssa.Function{g.libs["context"].Func("Work"), g.libs["context"].Func("AnyWork")}
	if h := g.libs["http"]; h != nil {
		out = append(out, h.Func("Work"))
	}
	return out
}

// canLose: a goroutine started at s has work, and main may not return without it: the program doesn't say so, and no library
// started it.
func (g *gen) canLose(s site) bool {
	if s.f != nil || home(s.i.Parent()) == g.libs["http"] || g.told(s.i.Pos(), saysLeft) {
		return false
	}
	return slices.ContainsFunc(g.c.runs(s), func(f *ssa.Function) bool {
		for i := range callsIn(f) {
			if len(g.n.jobs(i)) > 0 || g.coreCall(i.Common()) == "Work" {
				return true
			}
		}
		return false
	})
}
