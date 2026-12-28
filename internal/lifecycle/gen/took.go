package gen

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// What the model takes for granted of what is outside the program: a proof is only as good as that.

// granted lists the calls outside taken to return, and the loops taken to end by what is outside.
func (g *gen) granted() []string {
	names := map[string]map[string]bool{} // by package
	add := func(pkg, name string) {
		if names[pkg] == nil {
			names[pkg] = map[string]bool{}
		}
		names[pkg][name] = true
	}
	for _, f := range g.n.c.all {
		for i := range callsIn(f) {
			pkg, name := called(i.Common())
			if isLib(f) {
				if pkg == libPath+"core" && name == "Returns" {
					add(strings.TrimPrefix(home(f).Pkg.Path(), libPath), coreName(f))
				}
			} else if at := i.Common().StaticCallee(); g.n.mayHang(i) && name != "init" && g.asksOutside(pkg) && (at == nil || !sameAgain(at)) {
				add(pkg, name)
			}
		}
	}
	var out []string
	for _, pkg := range slices.Sorted(maps.Keys(names)) {
		out = append(out, fmt.Sprintf("returns: %s: %s", pkg, strings.Join(slices.Sorted(maps.Keys(names[pkg])), ", ")))
	}
	for _, f := range g.n.c.all {
		for ins := range instrs(f) {
			if _, ok := ins.(ssa.CallInstruction); (ok || g.toldSend(ins)) && g.told(ins.Pos(), saysReturns) {
				out = append(out, "returns: as the comment above it says"+g.line(ins.Pos()))
			}
		}
	}
	for _, f := range g.n.c.all {
		if isLib(f) {
			continue
		}
		for ins := range instrs(f) {
			if g.n.waitsTheirs(ins) && !g.told(ins.Pos(), saysReturns) {
				out = append(out, "returns: the wait for a channel that a library has"+g.line(ins.Pos()))
			}
		}
		for i := range callsIn(f) {
			pkg, name := called(i.Common())
			if v, ok := i.(ssa.Value); pkg == "net/http" && name == "Context" && ok && g.n.vals[v] {
				out = union(out, "ends: the context of a request, once its client goes")
			}
			if pkg == "net/http" && name == "Shutdown" && !limited(i.Common().Args[1]) {
				out = append(out, "returns: Server.Shutdown without a limit, once its clients let it"+g.line(i.Pos()))
			}
		}
	}
	for _, o := range g.n.hopes {
		if f := o.r.head.Parent(); !isLib(f) && o.ask != nil {
			_, name := called(&o.ask.Call)
			out = append(out, fmt.Sprintf("ends: the loop in %s, once %s lets it%s", f, name, g.line(o.ask.Pos())))
		}
	}
	return out
}

// limited: the context ends by itself, or has with the signal.
func limited(ctx ssa.Value) bool {
	x, ok := ctx.(*ssa.Extract)
	if !ok {
		return false
	}
	c, ok := x.Tuple.(*ssa.Call)
	if !ok {
		return false
	}
	_, name := called(&c.Call)
	return slices.Contains([]string{"WithTimeout", "WithTimeoutCause", "WithDeadline", "WithDeadlineCause", "NotifyContext"}, name)
}

// asksOutside: calls into the package may wait for a file, the network or a process, or nobody knows.
func (g *gen) asksOutside(path string) bool {
	first, _, _ := strings.Cut(path, "/")
	return g.foreign(path) || slices.Contains([]string{"os", "net", "syscall", "io", "bufio", "database"}, first)
}

// foreign: the package is neither Go's own nor translated, nor lib's.
func (g *gen) foreign(path string) bool {
	return path != "" && !g.std[path] && !g.own[path] && !strings.HasPrefix(path, libPath)
}

// mayHang: i calls what isn't translated, and the model goes on from there as if it had returned.
func (n *needs) mayHang(i ssa.CallInstruction) bool {
	if !n.c.of(i).outside || builtin(i.Common()) != "" {
		return false
	}
	f, _ := n.waitsOutside(i)
	return f == nil && !n.exits(i)
}
