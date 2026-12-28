package gen

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/pogo-p/pogo/internal/p"
)

// goroutines is how many a go statement that runs any number of times has at once at first, and requests how many come to
// a server; the search is done again with more while it stays small.
const goroutines, requests = 2, 2

const (
	manyGoroutines = "more goroutines of one kind at once"
	manyRequests   = "more requests at once"
)

// named are what core.p stops at.
var named = func() (out []string) {
	for _, m := range regexp.MustCompile(`\b(?:limit|grows)\("(.*?)"\)`).FindAllStringSubmatch(core, -1) {
		out = append(out, m[1])
	}
	return out
}()

func limitScenarios() string {
	var b strings.Builder
	for i, w := range named {
		fmt.Fprintf(&b, "scenario Limit%d observes eLimit { start state A { on eLimit do (w: string) { if (w == %q) { goto B; } } } cold state B { ignore eLimit; } }\n", i, w)
	}
	return b.String()
}

// limits are what there may be more of than the search had.
func limits(r p.Result) (out []string) {
	for i, w := range named {
		if r.Satisfied(fmt.Sprintf("Limit%d", i)) > 0 {
			out = append(out, w)
		}
	}
	if r.Satisfied("Few") > 0 {
		out = append(out, manyRequests)
	}
	return out
}

// many: nothing says how many times i runs.
func (c *calls) many(i ssa.CallInstruction) bool {
	if c.callers == nil {
		c.callers, c.any = c.whoCalls()
	}
	return c.g.n.flow[i.Parent()].many[i.Block().Index] || c.manyOf(i.Parent())
}

func (c *calls) manyOf(f *ssa.Function) bool {
	if is, ok := c.any[f]; ok {
		return is
	}
	c.any[f] = true // one that calls itself
	c.any[f] = slices.ContainsFunc(c.callers[f], c.many)
	return c.any[f]
}

// fixed: v is a number the program says itself.
func fixed(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.Const:
		return true
	case *ssa.Call:
		if f := x.Call.StaticCallee(); f != nil && isCore(f) && coreName(f) == "Requests" {
			return true
		}
		if builtin(&x.Call) == "len" {
			if s, ok := x.Call.Args[0].(*ssa.Slice); ok {
				_, ok = s.X.(*ssa.Alloc)
				return ok && s.Low == nil && s.High == nil
			}
		}
	}
	return false
}
