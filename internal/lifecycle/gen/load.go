// Package gen writes the P model of a Go process: Go's own operations over a heap of numbered objects (core.p), with the
// standard library's goroutines, locks and contexts as short Go code (lib) translated like the program.
package gen

import (
	"embed"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"io/fs"
	"maps"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/pogo-p/pogo/internal/lifecycle/infer"
)

//go:embed core.p
var core string

//go:embed lib
var lib embed.FS

const libPath = "github.com/pogo-p/pogo/internal/lifecycle/gen/lib/"

// short are the packages lib has a short version of, by import path.
var short = map[string]string{
	"context": "context", "sync": "sync", "sync/atomic": "atomic", "time": "time", "os/signal": "signal", "net/http": "http",
	"errors": "errors", "fmt": "fmt", "runtime": "runtime", "slices": "slices", "maps": "maps", "sort": "sort", "iter": "iter", "log": "log", "io": "io", "net": "net", "bufio": "bufio", "os": "os",
}

// ifUsed are those of them that only some programs import.
var ifUsed = []string{"net/http", "slices", "maps", "sort", "iter", "net", "bufio"}

// asIs are libraries whose own code is translated.
var asIs = []string{"golang.org/x/sync/errgroup", "golang.org/x/sync/semaphore", "golang.org/x/sync/singleflight", "container/list", "container/heap"}

// Mains are the import paths of the programs among the packages that match patterns. It fails if none uses one of the
// modules to follow.
func Mains(dir string, follow []string, patterns ...string) ([]string, error) {
	mode := packages.NeedName
	if len(follow) > 0 {
		mode |= packages.NeedImports | packages.NeedDeps | packages.NeedModule
	}
	pkgs, err := packages.Load(&packages.Config{Dir: dir, Mode: mode}, patterns...)
	if err != nil {
		return nil, err
	}
	if err := infer.LoadErrors(pkgs); err != nil {
		return nil, err
	}
	used := map[string]bool{}
	packages.Visit(pkgs, nil, func(p *packages.Package) {
		if p.Module != nil && !p.Module.Main {
			used[p.Module.Path] = true
		}
	})
	for _, m := range follow {
		if !used[m] {
			return nil, fmt.Errorf("gen.follow: no package here uses a module %s", m)
		}
	}
	var out []string
	for _, p := range pkgs {
		if p.PkgPath == "command-line-arguments" {
			return nil, fmt.Errorf("%s: name the package's directory, not its files", strings.Join(patterns, " "))
		}
		if p.Name == "main" {
			out = append(out, p.PkgPath)
		}
	}
	return out, nil
}

// load reads the program's own packages, those of the modules to follow, and lib, and builds them.
func load(dir, pattern string, follow []string) (*gen, error) {
	look, err := packages.Load(&packages.Config{Dir: dir,
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedImports | packages.NeedDeps | packages.NeedModule}, pattern)
	if err != nil {
		return nil, err
	}
	if err := infer.LoadErrors(look); err != nil {
		return nil, err
	}
	g := &gen{own: map[string]bool{}, std: map[string]bool{}, says: map[string]map[int]string{}, libs: map[string]*ssa.Package{}, swapped: map[*ssa.Function]*ssa.Function{},
		src: &source{lines: map[string][]string{}, selects: map[token.Pos]string{}}}
	names := []string{"context", "os", "sync", "time"}
	packages.Visit(look, nil, func(p *packages.Package) {
		switch {
		case p.PkgPath == look[0].PkgPath || p.Module != nil && (p.Module.Main || slices.Contains(follow, p.Module.Path) && !messages(p)):
			g.own[p.PkgPath] = true
			names = append(names, p.PkgPath)
			for i := range p.Imports {
				if slices.Contains(ifUsed, i) {
					names = append(names, i, "iter")
				}
			}
		case slices.Contains(asIs, p.PkgPath):
			g.own[p.PkgPath] = true
			names = append(names, p.PkgPath)
		case p.PkgPath == "net/http":
			names = append(names, p.PkgPath)
		}
		g.std[p.PkgPath] = p.Module == nil && !g.own[p.PkgPath]
	})
	for _, name := range slices.Clone(names) {
		more, err := importsOf(short[name])
		if err != nil {
			return nil, err
		}
		names = append(names, more...)
	}
	slices.Sort(names)
	pkgs, err := packages.Load(&packages.Config{Dir: dir, Mode: packages.LoadSyntax}, slices.Compact(names)...)
	if err != nil {
		return nil, err
	}
	if err := infer.LoadErrors(pkgs); err != nil {
		return nil, err
	}
	var spkgs []*ssa.Package
	g.prog, spkgs = ssautil.Packages(pkgs, ssa.InstantiateGenerics)
	known := map[string]*types.Package{}
	for i, p := range pkgs {
		for _, d := range p.Types.Imports() {
			if known[d.Path()] == nil {
				known[d.Path()] = d
			}
		}
		if p.PkgPath == look[0].PkgPath {
			g.main = spkgs[i]
		}
	}
	for _, p := range pkgs {
		known[p.PkgPath] = p.Types
	}
	for i, p := range pkgs {
		if g.own[p.PkgPath] {
			g.comments(p)
			if err := g.src.read(p); err != nil {
				return nil, err
			}
			spkgs[i].Build()
		}
	}
	if g.main == nil || g.main.Func("main") == nil {
		return nil, fmt.Errorf("%s is no program", pattern)
	}
	g.src.dir = filepath.Dir(g.at(g.main.Func("main").Pos()).Filename)
	if g.src.root = g.src.dir; look[0].Module != nil {
		g.src.root = look[0].Module.Dir
	}
	g.inTime = g.limited(known["net/http"])
	if err := g.loadLib(pkgs[0].Fset, known); err != nil {
		return nil, err
	}
	return g, g.findEntries()
}

// messages: all of p is made by protoc. What it declares holds data, with thousands of methods for the protobuf library.
func messages(p *packages.Package) bool {
	return !slices.ContainsFunc(p.GoFiles, func(f string) bool { return !strings.HasSuffix(f, ".pb.go") })
}

// importsOf are the library's packages that a short version imports.
func importsOf(name string) (out []string, err error) {
	files, err := fs.Glob(lib, path.Join("lib", name, "*.go"))
	for _, f := range files {
		src, err := lib.ReadFile(f)
		if err != nil {
			return nil, err
		}
		parsed, err := parser.ParseFile(token.NewFileSet(), f, src, parser.ImportsOnly)
		if err != nil {
			return nil, err
		}
		for _, i := range parsed.Imports {
			if p, _ := strconv.Unquote(i.Path.Value); !strings.HasPrefix(p, libPath) {
				out = append(out, p)
			}
		}
	}
	return out, err
}

// loadLib type checks and builds the short versions of those packages the program has.
func (g *gen) loadLib(fset *token.FileSet, known map[string]*types.Package) error {
	done := map[string]*types.Package{}
	var one func(p string) (*types.Package, error)
	imp := importer(func(p string) (*types.Package, error) {
		if name, ok := strings.CutPrefix(p, libPath); ok {
			return one(name)
		}
		if known[p] == nil {
			return nil, fmt.Errorf("%s isn't loaded", p)
		}
		return known[p], nil
	})
	one = func(name string) (*types.Package, error) {
		if done[name] != nil {
			return done[name], nil
		}
		files, err := fs.Glob(lib, path.Join("lib", name, "*.go"))
		if err != nil {
			return nil, err
		}
		var syntax []*ast.File
		for _, f := range files {
			src, err := lib.ReadFile(f)
			if err != nil {
				return nil, err
			}
			parsed, err := parser.ParseFile(fset, f, src, parser.SkipObjectResolution)
			if err == nil {
				if more := askers(fset, parsed, src); more != "" {
					parsed, err = parser.ParseFile(fset, f, string(src)+more, parser.SkipObjectResolution)
				}
			}
			if err != nil {
				return nil, err
			}
			syntax = append(syntax, parsed)
		}
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
			Implicits: map[ast.Node]types.Object{}, Scopes: map[ast.Node]*types.Scope{}, Selections: map[*ast.SelectorExpr]*types.Selection{},
			Instances: map[*ast.Ident]types.Instance{}, FileVersions: map[*ast.File]string{}}
		pkg, err := (&types.Config{Importer: imp, GoVersion: "go1.24"}).Check(libPath+name, fset, syntax, info)
		if err != nil {
			return nil, err
		}
		for _, d := range pkg.Imports() {
			if g.prog.Package(d) == nil {
				g.prog.CreatePackage(d, nil, nil, true)
			}
		}
		done[name] = pkg
		sp := g.prog.CreatePackage(pkg, syntax, info, true)
		sp.Build()
		g.libs[name] = sp
		return pkg, nil
	}
	for _, path := range slices.Sorted(maps.Keys(short)) {
		name := short[path]
		if slices.Contains(ifUsed, path) {
			needs, err := importsOf(name)
			if err != nil {
				return err
			}
			if slices.ContainsFunc(append(needs, path), func(p string) bool { return known[p] == nil }) {
				continue // the program doesn't use it
			}
		}
		if _, err := one(name); err != nil {
			return err
		}
	}
	return nil
}

// askers are types that have lib's functions of any type for certain ones: ssa makes those of a type's methods on demand,
// and what they refer to.
func askers(fset *token.FileSet, f *ast.File, src []byte) string {
	var out strings.Builder
	at := func(p token.Pos) int { return fset.Position(p).Offset }
	for _, d := range f.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Type.TypeParams == nil || !fn.Name.IsExported() {
			continue
		}
		var names []string
		for _, l := range fn.Type.TypeParams.List {
			for _, n := range l.Names {
				names = append(names, n.Name)
			}
		}
		ps, of := src[at(fn.Type.TypeParams.Opening):at(fn.Type.TypeParams.Closing)+1], strings.Join(names, ", ")
		fmt.Fprintf(&out, "\ntype of%s%s struct{}\nfunc (of%[1]s[%[3]s]) get() any { return %[1]s[%[3]s] }\n", fn.Name.Name, ps, of)
	}
	return out.String()
}

// instance is lib's function f for the types.
func (g *gen) instance(f *ssa.Function, ts []types.Type) *ssa.Function {
	t, err := types.Instantiate(nil, f.Pkg.Pkg.Scope().Lookup("of"+f.Name()).Type(), ts, false)
	if err != nil {
		return f
	}
	for _, ins := range g.prog.LookupMethod(t, f.Pkg.Pkg, "get").Blocks[0].Instrs {
		for _, o := range ins.Operands(nil) {
			if of, ok := (*o).(*ssa.Function); ok {
				return of
			}
		}
	}
	return f
}

type importer func(string) (*types.Package, error)

func (f importer) Import(p string) (*types.Package, error) { return f(p) }

// swap is lib's version of f, or f itself.
func (g *gen) swap(f *ssa.Function) *ssa.Function {
	if f == nil {
		return nil
	}
	if s, ok := g.swapped[f]; ok {
		return s
	}
	s := g.swapFor(f)
	g.swapped[f] = s
	return s
}

// ours is lib's version of a variable, if there is one.
func (g *gen) ours(v *ssa.Global) *ssa.Global {
	if sp := g.libs[short[v.Pkg.Pkg.Path()]]; sp != nil && sp.Var(v.Name()) != nil {
		return sp.Var(v.Name())
	}
	return v
}

// theirVar: v is a variable of a library that isn't translated.
func (g *gen) theirVar(v *ssa.Global) bool {
	return g.ours(v) == v && !g.translated(v.Pkg.Pkg)
}

// translated: p is the program's own, or a short version.
func (g *gen) translated(p *types.Package) bool {
	return g.own[p.Path()] || strings.HasPrefix(p.Path(), libPath)
}

// callee is the function a call says it calls, lib's version if there is one.
func (g *gen) callee(c *ssa.CallCommon) *ssa.Function {
	if f := g.instead[c]; f != nil {
		return f
	}
	s := c.StaticCallee()
	if s != nil && s.String() == "fmt.Errorf" {
		if k, ok := c.Args[0].(*ssa.Const); !ok || len(wrapped(constant.StringVal(k.Value))) > 0 {
			return g.libs["fmt"].Func("Wrapf")
		}
	}
	if s != nil && s.String() == "syscall.Kill" && ownPid(c.Args[0]) && g.libs["signal"] != nil {
		return g.libs["signal"].Func("Kill")
	}
	return g.swap(s)
}

// ownPid: v is the program's own process.
func ownPid(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	if !ok {
		return false
	}
	f := c.Call.StaticCallee()
	return f != nil && (f.String() == "os.Getpid" || f.String() == "syscall.Getpid")
}

func (g *gen) swapFor(f *ssa.Function) *ssa.Function {
	from := f
	if f.Origin() != nil {
		from = f.Origin()
	}
	o, ok := from.Object().(*types.Func)
	if !ok || o.Pkg() == nil || short[o.Pkg().Path()] == "" || from.Synthetic != "" && from.Blocks != nil && len(from.Blocks) > 0 {
		return f
	}
	sp := g.libs[short[o.Pkg().Path()]]
	if sp == nil {
		return f
	}
	recv := o.Signature().Recv()
	if recv == nil {
		if s := sp.Func(o.Name()); s != nil && len(f.TypeArgs()) > 0 {
			return g.instance(s, f.TypeArgs())
		} else if s != nil {
			return s
		}
		return f
	}
	if g.inTime && o.FullName() == "(*net/http.Transport).RoundTrip" {
		return f // for a client that waits no longer
	}
	t := f.Signature.Recv().Type()
	m := g.mapped(t)
	if m == t { // a function with the receiver first, where lib has no such type
		if n, ok := types.Unalias(deref(t)).(*types.Named); ok && sp.Func(n.Obj().Name()+"_"+o.Name()) != nil {
			return sp.Func(n.Obj().Name() + "_" + o.Name())
		}
		return f
	}
	name := o.Name()
	if name == "Do" && o.Pkg().Path() == "net/http" && g.inTime {
		name = "doInTime"
	}
	if g.prog.MethodSets.MethodSet(m).Lookup(sp.Pkg, name) == nil {
		return f // it returns: lib_test.go has those that don't
	}
	return g.prog.LookupMethod(m, sp.Pkg, name)
}

// mapped is lib's version of a type of the library, or t.
func (g *gen) mapped(t types.Type) types.Type {
	switch n := types.Unalias(t).(type) {
	case *types.Pointer:
		if m := g.mapped(n.Elem()); m != n.Elem() {
			return types.NewPointer(m)
		}
	case *types.Named:
		o := n.Obj()
		if o.Pkg() == nil || short[o.Pkg().Path()] == "" {
			return t
		}
		sp := g.libs[short[o.Pkg().Path()]]
		if sp == nil {
			return t
		}
		mine, ok := sp.Pkg.Scope().Lookup(o.Name()).(*types.TypeName)
		if !ok {
			return t
		}
		if args := n.TypeArgs(); args.Len() > 0 {
			var ts []types.Type
			for i := range args.Len() {
				ts = append(ts, args.At(i))
			}
			inst, err := types.Instantiate(nil, mine.Type(), ts, false)
			if err != nil {
				return t
			}
			return inst
		}
		return mine.Type()
	}
	return t
}

// hasBody: f is translated.
func (g *gen) hasBody(f *ssa.Function) bool {
	if f == nil || len(f.Blocks) == 0 {
		return false
	}
	p := home(f)
	if p == nil {
		if o := f.Object(); o != nil && o.Pkg() != nil {
			return f.Synthetic != "" || g.translated(o.Pkg())
		}
		return f.Synthetic != ""
	}
	return g.translated(p.Pkg) && !isCore(f)
}

// home is the package that has f, or what f is one of.
func home(f *ssa.Function) *ssa.Package {
	for f.Parent() != nil {
		f = f.Parent()
	}
	if f.Origin() != nil {
		f = f.Origin()
	}
	return f.Pkg
}

func coreName(f *ssa.Function) string {
	if f.Origin() != nil {
		return f.Origin().Name()
	}
	return f.Name()
}

func isCore(f *ssa.Function) bool {
	p := home(f)
	return p != nil && p.Pkg.Path() == libPath+"core"
}

// coreCall is the name of the function of core that c calls, or "".
func (g *gen) coreCall(c *ssa.CallCommon) string {
	if f := g.callee(c); f != nil && isCore(f) {
		return coreName(f)
	}
	return ""
}

// isLib: f is of a short version of a library.
func isLib(f *ssa.Function) bool {
	p := home(f)
	return p != nil && strings.HasPrefix(p.Pkg.Path(), libPath)
}

// wrapped are the arguments that have a %w in the format of an Errorf.
func wrapped(format string) (which []int) {
	arg := 0
	for i := 0; i < len(format); i++ {
		if format[i] != '%' {
			continue
		}
	verb:
		for i++; i < len(format); i++ {
			switch c := format[i]; {
			case c == '[':
				end := strings.IndexByte(format[i:], ']')
				if end < 0 {
					break verb
				}
				if n, err := strconv.Atoi(format[i+1 : i+end]); err == nil {
					arg = n - 1
				}
				i += end
			case c == '*':
				arg++
			case strings.IndexByte("+-# 0123456789.", c) < 0:
				if c == 'w' {
					which = append(which, arg)
				}
				if c != '%' {
					arg++
				}
				break verb
			}
		}
	}
	return which
}
