package p

import (
	"fmt"
	"slices"
)

// ForeignValue is a value of a foreign type (`type T;`), implemented in Go. P clones the arguments of a foreign call,
// so Clone must deep-copy anything mutable; Key must be equal exactly when Equal is true.
type ForeignValue interface {
	Clone() ForeignValue
	Equal(ForeignValue) bool
	Key() string // canonical encoding: set and map keys, exhaustive-search fingerprints
	String() string
}

// ForeignV is a foreign type's value; a foreign variable starts as null.
type ForeignV struct {
	Type string
	X    ForeignValue
}

func (v ForeignV) String() string { return v.X.String() }
func (ForeignV) value()           {}

// ForeignFunc implements a foreign function (`fun F(...): T;`). Workers call it concurrently, each with its own
// values, so it must keep no state outside its arguments and results.
type ForeignFunc func(c *Call, args []Value) Value

// Call is what a foreign function may do in the machine that calls it.
type Call struct{ m *machine }

// Choose picks one of 0..n-1 the way P's choose does: the checker explores every result.
func (c *Call) Choose(n int) int {
	if n <= 0 || n > maxChoices {
		panic(fmt.Sprintf("foreign function chose from %d values: need 1..%d", n, maxChoices))
	}
	return c.m.pick(n)
}

// Log adds a line to the failing schedule's trace.
func (c *Call) Log(format string, args ...any) {
	if c.m.r.tracing {
		c.m.r.log("%s: %s", c.m, fmt.Sprintf(format, args...))
	}
}

// Self is the calling machine.
func (c *Call) Self() MachineV { return c.m.self.(MachineV) }

// Foreign implements a foreign function: name is F for a global one, Machine.F for one declared in a machine.
func (prog *Program) Foreign(name string, f ForeignFunc) {
	if prog.foreign == nil {
		prog.foreign = map[string]ForeignFunc{}
	}
	prog.foreign[name] = f
}

// Unimplemented lists the foreign functions with no Go implementation, sorted.
func (prog *Program) Unimplemented() []string {
	var out []string
	add := func(f *FunDecl) {
		if f.Foreign != "" && prog.foreign[f.Foreign] == nil {
			out = append(out, f.Foreign)
		}
	}
	for _, f := range prog.Funs {
		add(f)
	}
	for _, m := range prog.Machines {
		for _, f := range m.Funs {
			add(f)
		}
	}
	slices.Sort(out)
	return out
}

// callForeign runs a foreign function's Go implementation, checking its result against the declared type.
func (m *machine) callForeign(f *FunDecl, args []Value) Value {
	impl := m.r.prog.foreign[f.Foreign]
	if impl == nil {
		m.fail(f.Pos, "foreign function %s has no Go implementation", f.Foreign)
	}
	v := impl(&m.foreign, deepCopyAll(args)) // Go code may mutate its arguments in place
	if f.Ret == nil {
		return Null
	}
	if v == nil || !Conforms(v, f.Ret) {
		m.fail(f.Pos, "foreign function %s returned %v, not a %s", f.Foreign, v, newChecker(m.r.prog).typ(f.Ret))
	}
	return v
}
