package lint

import (
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/ast/inspector"
)

// place says how near a function is to package main's func main.
type place int

const (
	elsewhere place = iota
	mainPart        // only main and its parts use it, and in no go statement: such as run in `err := run()`
	firstCtx        // the same, and nothing that uses it has a ctx to pass
	inMain          // func main itself
)

// places finds main and its parts; every other function is elsewhere.
func places(p *analysis.Pass) map[types.Object]place {
	main := p.Pkg.Scope().Lookup("main")
	if p.Pkg.Name() != "main" || main == nil {
		return nil
	}
	type use struct {
		by     types.Object
		atMost place
	}
	uses := map[types.Object][]use{}
	in := map[types.Object]place{main: inMain}
	for f := range files(p, false) {
		for c := range f.Preorder((*ast.Ident)(nil)) {
			fn, ok := p.TypesInfo.Uses[c.Node().(*ast.Ident)].(*types.Func)
			if !ok || fn == main || fn.Pkg() != p.Pkg || fn.Signature().Recv() != nil {
				continue
			}
			u := use{enclosing(p, c), firstCtx}
			if ctxInScope(p, c.Node().Pos()) {
				u.atMost = mainPart
			}
			for range c.Enclosing((*ast.GoStmt)(nil)) {
				u.atMost = elsewhere
			}
			uses[fn] = append(uses[fn], u)
			in[fn] = firstCtx
		}
	}
	for changed := true; changed; {
		changed = false
		for fn, us := range uses {
			was := in[fn]
			for _, u := range us {
				in[fn] = min(in[fn], u.atMost, in[u.by])
			}
			changed = changed || in[fn] != was
		}
	}
	return in
}

// enclosing is the function c is in, nil for a method or outside of one.
func enclosing(p *analysis.Pass, c inspector.Cursor) types.Object {
	for d := range c.Enclosing((*ast.FuncDecl)(nil)) {
		if fd := d.Node().(*ast.FuncDecl); fd.Recv == nil {
			return p.TypesInfo.Defs[fd.Name]
		}
	}
	return nil
}

// ctxInScope: code at pos can name a ctx.
func ctxInScope(p *analysis.Pass, pos token.Pos) bool {
	for s := p.Pkg.Scope().Innermost(pos); s != nil; s = s.Parent() {
		for _, name := range s.Names() {
			if v, ok := s.Lookup(name).(*types.Var); ok && isCtx(v.Type()) && (v.Pos() < pos || v.Parent() == p.Pkg.Scope()) {
				return true
			}
		}
	}
	return false
}
