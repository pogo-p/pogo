package gen

import (
	"go/token"
	"go/types"
	"os"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

// TestLibraryComplete: whatever a package has that a short version takes the place of, the short version has too, or it is
// known to return.
func TestLibraryComplete(t *testing.T) {
	var paths []string
	for path, name := range short {
		paths = append(paths, path, libPath+name)
	}
	ps, err := packages.Load(&packages.Config{Mode: packages.NeedName | packages.NeedTypes | packages.NeedImports | packages.NeedDeps}, paths...)
	if err != nil {
		t.Fatal(err)
	}
	by := map[string]*types.Package{}
	for _, p := range ps {
		by[p.PkgPath] = p.Types
	}
	var missing []string
	for path, name := range short {
		r, l := by[path], by[libPath+name]
		if r == nil || l == nil {
			t.Fatalf("%s or its short version isn't there", path)
		}
		for _, n := range r.Scope().Names() {
			if !token.IsExported(n) {
				continue
			}
			switch o := r.Scope().Lookup(n).(type) {
			case *types.Func:
				if l.Scope().Lookup(n) == nil {
					missing = append(missing, path+"."+n)
				}
			case *types.TypeName:
				ms := types.NewMethodSet(types.NewPointer(o.Type()))
				if types.IsInterface(o.Type()) || o.IsAlias() {
					continue
				}
				m, _ := l.Scope().Lookup(n).(*types.TypeName)
				for s := range ms.Methods() {
					f := s.Obj()
					if !f.Exported() || l.Scope().Lookup(n+"_"+f.Name()) != nil {
						continue
					}
					if m == nil || types.NewMethodSet(types.NewPointer(m.Type())).Lookup(l, f.Name()) == nil {
						missing = append(missing, path+"."+n+"."+f.Name())
					}
				}
			}
		}
	}
	b, err := os.ReadFile("testdata/returns.txt")
	if err != nil {
		t.Fatal(err)
	}
	known := strings.Fields(string(b))
	for _, m := range missing {
		if !slices.Contains(known, m) {
			t.Errorf("%s has no short version: write one if it can wait for others or changes what they see, or add it to testdata/returns.txt", m)
		}
	}
	for _, m := range known {
		if !slices.Contains(missing, m) {
			t.Errorf("testdata/returns.txt has %s, which has a short version or is gone", m)
		}
	}
}
