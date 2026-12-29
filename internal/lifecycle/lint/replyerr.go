package lint

import (
	"cmp"
	"go/ast"
	"go/types"
	"reflect"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/inspect"
	"golang.org/x/tools/go/ast/edge"
	"golang.org/x/tools/go/ast/inspector"
)

var ReplyErr = &analysis.Analyzer{
	Name:     "replyerr",
	Doc:      "the code reads the error field of a reply it decodes: a server may report an error with HTTP 200",
	Requires: []*analysis.Analyzer{inspect.Analyzer},
	Run:      replyErr,
}

// replyErr reports structs of which the code reads the data but none of the fields that say the request failed. Only
// structs no other package can name, as a read there is out of sight, and none the code fills in itself.
func replyErr(p *analysis.Pass) (any, error) {
	read, set := fieldUses(p)
	for f := range files(p, false) {
		for c := range f.Preorder((*ast.StructType)(nil)) {
			st, ok := p.TypesInfo.TypeOf(c.Node().(*ast.StructType)).(*types.Struct)
			if !ok || inExported(c) {
				continue
			}
			var says *types.Var // the first field that says the request failed
			var checked, used, filled bool
			for i := range st.NumFields() {
				v := st.Field(i)
				switch name := jsonName(st, i); {
				case name == "":
					continue
				case saysFailed(st, i, name):
					says = cmp.Or(says, v)
					checked = checked || read[v]
				default:
					used = used || read[v]
				}
				filled = filled || set[v]
			}
			if says != nil && used && !checked && !filled {
				p.Reportf(says.Pos(), "%s is decoded but never read: a reply that reports an error is taken as success; check it before the data", says.Name())
			}
		}
	}
	return nil, nil
}

// fieldUses is the struct fields the package's hand-written code reads, and those it fills in.
func fieldUses(p *analysis.Pass) (read, set map[*types.Var]bool) {
	read, set = map[*types.Var]bool{}, map[*types.Var]bool{}
	for f := range files(p, false) {
		for c := range f.Preorder((*ast.SelectorExpr)(nil), (*ast.CompositeLit)(nil)) {
			switch n := c.Node().(type) {
			case *ast.SelectorExpr:
				v, ok := p.TypesInfo.Uses[n.Sel].(*types.Var)
				if !ok || !v.IsField() {
					continue
				}
				if c.ParentEdgeKind() == edge.AssignStmt_Lhs {
					set[v.Origin()] = true
				} else {
					read[v.Origin()] = true
				}
			case *ast.CompositeLit:
				t := p.TypesInfo.TypeOf(n).Underlying()
				if ptr, ok := t.(*types.Pointer); ok { // the {...} in []*T{{...}}
					t = ptr.Elem().Underlying()
				}
				if st, ok := t.(*types.Struct); ok && len(n.Elts) > 0 {
					for v := range st.Fields() {
						set[v.Origin()] = true
					}
				}
			}
		}
	}
	return read, set
}

// inExported: the struct is part of an exported type.
func inExported(c inspector.Cursor) bool {
	for ts := range c.Enclosing((*ast.TypeSpec)(nil)) {
		if ts.Node().(*ast.TypeSpec).Name.IsExported() {
			return true
		}
	}
	return false
}

// saysFailed: field i of st, name in JSON, says whether the request failed.
func saysFailed(st *types.Struct, i int, name string) bool {
	switch name {
	case "retcode", "retmsg", "errcode", "errorcode", "err", "error", "errors", "errmsg", "errormsg", "errormessage":
		return true
	case "code": // a currency's or a country's, unless a message explains it
		for j := range st.NumFields() {
			if n := jsonName(st, j); n == "msg" || n == "message" {
				return true
			}
		}
	case "success", "ok":
		b, ok := st.Field(i).Type().Underlying().(*types.Basic)
		return ok && b.Kind() == types.Bool
	}
	return false
}

// jsonName is field i's name in its json tag, in lower case without underscores; "" without one.
func jsonName(st *types.Struct, i int) string {
	name, _, _ := strings.Cut(reflect.StructTag(st.Tag(i)).Get("json"), ",")
	return strings.ToLower(strings.ReplaceAll(name, "_", ""))
}
