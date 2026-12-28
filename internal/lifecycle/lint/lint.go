// Package lint holds the analyzers `pogo lint` runs: contexts flow from main, goroutines can be stopped, and only
// func main owns signals and exit.
package lint

import (
	"go/ast"
	"go/types"
	"iter"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/inspector"
	"golang.org/x/tools/go/types/typeutil"
)

// Analyzers is every rule, in the order they report.
var Analyzers = []*analysis.Analyzer{CtxRoot, GoCtx, Sleep, Shutdown, CtxFirst, CtxField, ReplyErr}

var CtxRoot = &analysis.Analyzer{
	Name:     "ctxroot",
	Doc:      "context.Background and context.TODO only in func main or tests: every other ctx comes from main's",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: calls(func(p *analysis.Pass, c *ast.CallExpr, fn string, inMain bool) {
		if (fn == "context.Background" || fn == "context.TODO") && !inMain {
			p.Reportf(c.Pos(), "%s outside func main: take a ctx from the caller, so a stop reaches it", fn)
		}
	}),
}

var Sleep = &analysis.Analyzer{
	Name:     "sleep",
	Doc:      "no time.Sleep outside tests: it ignores cancellation, so a stop waits it out",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: calls(func(p *analysis.Pass, c *ast.CallExpr, fn string, _ bool) {
		if fn == "time.Sleep" {
			p.Reportf(c.Pos(), "time.Sleep ignores ctx: select on ctx.Done() and a time.Timer")
		}
	}),
}

var Shutdown = &analysis.Analyzer{
	Name:     "shutdown",
	Doc:      "signal handling, os.Exit and log.Fatal only in func main",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: calls(func(p *analysis.Pass, c *ast.CallExpr, fn string, inMain bool) {
		if msg, ok := mainOnly[fn]; ok && !inMain {
			p.Reportf(c.Pos(), "%s", msg)
		}
	}),
}

// mainOnly are the calls Shutdown allows only in func main, and why.
var mainOnly = map[string]string{
	"os/signal.Notify":        "signal handling outside func main: main turns signals into ctx cancellation",
	"os/signal.NotifyContext": "signal handling outside func main: main turns signals into ctx cancellation",
	"os.Exit":                 "os.Exit outside func main skips every component's stop: return an error",
	"log.Fatal":               "log.Fatal outside func main skips every component's stop: return an error",
	"log.Fatalf":              "log.Fatal outside func main skips every component's stop: return an error",
	"log.Fatalln":             "log.Fatal outside func main skips every component's stop: return an error",
}

var GoCtx = &analysis.Analyzer{
	Name:     "goctx",
	Doc:      "every go statement passes or captures a context.Context, so the goroutine can be stopped",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: nodes(func(p *analysis.Pass, g *ast.GoStmt) {
		if !mentionsCtx(p, g.Call) {
			p.Reportf(g.Pos(), "goroutine without a context.Context: nothing can stop it")
		}
	}),
}

var CtxFirst = &analysis.Analyzer{
	Name:     "ctxfirst",
	Doc:      "a context.Context parameter comes first",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: nodes(func(p *analysis.Pass, ft *ast.FuncType) {
		for i, fld := range ft.Params.List {
			if i > 0 && isCtx(p.TypesInfo.TypeOf(fld.Type)) {
				p.Reportf(fld.Pos(), "context.Context must be the first parameter")
			}
		}
	}),
}

var CtxField = &analysis.Analyzer{
	Name:     "ctxfield",
	Doc:      "no context.Context in struct fields: pass it to each call, so a stop reaches the work in flight",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run: nodes(func(p *analysis.Pass, st *ast.StructType) {
		for _, fld := range st.Fields.List {
			if isCtx(p.TypesInfo.TypeOf(fld.Type)) {
				p.Reportf(fld.Pos(), "context.Context stored in a struct: pass it as the first argument instead")
			}
		}
	}),
}

// nodes visits every T in the package's hand-written files, tests included.
func nodes[T ast.Node](visit func(p *analysis.Pass, n T)) func(*analysis.Pass) (any, error) {
	return func(p *analysis.Pass) (any, error) {
		var zero T
		for f := range files(p, true) {
			for c := range f.Preorder(zero) {
				visit(p, c.Node().(T))
			}
		}
		return nil, nil
	}
}

// calls visits every static call in hand-written non-test files, with the function as "importpath.Name" and whether the call is inside package main's func main.
func calls(visit func(p *analysis.Pass, c *ast.CallExpr, fn string, inMain bool)) func(*analysis.Pass) (any, error) {
	return func(p *analysis.Pass) (any, error) {
		for f := range files(p, false) {
			for c := range f.Preorder((*ast.CallExpr)(nil)) {
				call := c.Node().(*ast.CallExpr)
				fn := typeutil.StaticCallee(p.TypesInfo, call)
				if fn == nil || fn.Pkg() == nil { // methods count too: (*log.Logger).Fatal exits like log.Fatal
					continue
				}
				inMain := false
				for d := range c.Enclosing((*ast.FuncDecl)(nil)) {
					fd := d.Node().(*ast.FuncDecl)
					inMain = p.Pkg.Name() == "main" && fd.Recv == nil && fd.Name.Name == "main"
				}
				visit(p, call, fn.Pkg().Path()+"."+fn.Name(), inMain)
			}
		}
		return nil, nil
	}
}

// files yields the cursors of the package's files, skipping generated ones (their authors can't follow a finding)
// and, unless tests, _test.go files.
func files(p *analysis.Pass, tests bool) iter.Seq[inspector.Cursor] {
	return func(yield func(inspector.Cursor) bool) {
		for c := range p.ResultOf[inspect.Analyzer].(*inspector.Inspector).Root().Children() {
			f := c.Node().(*ast.File)
			if ast.IsGenerated(f) || !tests && strings.HasSuffix(p.Fset.File(f.Pos()).Name(), "_test.go") {
				continue
			}
			if !yield(c) {
				return
			}
		}
	}
}

func isCtx(t types.Type) bool {
	n, ok := t.(*types.Named)
	if !ok {
		return false
	}
	o := n.Obj()
	return o.Pkg() != nil && o.Pkg().Path() == "context" && o.Name() == "Context"
}

// mentionsCtx: the call passes a ctx, or its func literal uses one.
func mentionsCtx(p *analysis.Pass, call *ast.CallExpr) bool {
	found := false
	ast.Inspect(call, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok && isCtx(p.TypesInfo.TypeOf(e)) {
			found = true
		}
		return !found
	})
	return found
}
