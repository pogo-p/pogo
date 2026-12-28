package infer

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// resource is what an acquiring call takes until one of its releases runs.
type resource struct {
	release []string
	byValue bool // the call's result is the resource (a tx); else its receiver (a mutex)
	what    string
}

var (
	txEnds   = []string{"(*database/sql.Tx).Commit", "(*database/sql.Tx).Rollback"}
	acquires = map[string]resource{
		"(*database/sql.DB).BeginTx": {txEnds, true, "tx"},
		"(*database/sql.DB).Begin":   {txEnds, true, "tx"},
		"(*database/sql.DB).Conn":    {[]string{"(*database/sql.Conn).Close"}, true, "conn"},
		"(*sync.Mutex).Lock":         {[]string{"(*sync.Mutex).Unlock"}, false, "mutex"},
		"(*sync.RWMutex).Lock":       {[]string{"(*sync.RWMutex).Unlock"}, false, "mutex"},
		"(*sync.RWMutex).RLock":      {[]string{"(*sync.RWMutex).RUnlock"}, false, "read lock"},
	}
	releasing = func() map[string]bool {
		m := map[string]bool{}
		for _, r := range acquires {
			for _, n := range r.release {
				m[n] = true
			}
		}
		return m
	}()
	// takes are the *sql.DB methods that take a connection from the pool for as long as they run (or the tx or rows
	// they return stay open).
	takes = func() map[string]bool {
		m := map[string]bool{}
		for _, n := range strings.Fields(`BeginTx Begin Conn ExecContext Exec QueryContext Query QueryRowContext
			QueryRow PrepareContext Prepare PingContext Ping`) {
			m["(*database/sql.DB)."+n] = true
		}
		return m
	}()
)

// holds lists what each function on path holds at its call along the path: a resource acquired before the call
// and not released on every way to it. Function values (closures, go) run later, so only plain calls count.
func (a *analysis) holds(path []edge, takers []string) []string {
	var out []string
	for i, e := range path {
		if e.call == nil || e.how != "calls" && i < len(path)-1 {
			continue
		}
		for _, q := range a.held(e.from, e.ins) {
			out = append(out, a.describe(q, e.from, takers))
		}
	}
	return out
}

// held are fn's acquiring calls still held at at.
func (a *analysis) held(fn *ssa.Function, at ssa.Instruction) []*ssa.Call {
	if h, ok := a.heldAt[at]; ok {
		return h
	}
	var acqs, rels []*ssa.Call
	for _, e := range a.fnEdges(fn) {
		c, ok := e.ins.(*ssa.Call) // a deferred release runs at return, after every call in fn
		if !ok {
			continue
		}
		if n := fullName(e.to); releasing[n] {
			rels = append(rels, c)
		} else if _, ok := acquires[n]; ok {
			acqs = append(acqs, c)
		}
	}
	var out []*ssa.Call
	for _, q := range acqs {
		r := acquires[fullName(q.Call.StaticCallee())]
		if Before(q, at) && !slices.ContainsFunc(rels, func(rel *ssa.Call) bool {
			return a.releasesOf(r, q, rel) && (rel == at || Before(q, rel) && Before(rel, at))
		}) {
			out = append(out, q)
		}
	}
	a.heldAt[at] = out
	return out
}

// releasesOf: rel releases what q acquired.
func (a *analysis) releasesOf(r resource, q, rel *ssa.Call) bool {
	if !slices.Contains(r.release, fullName(rel.Call.StaticCallee())) || len(rel.Call.Args) == 0 {
		return false
	}
	if r.byValue {
		ex, ok := resolve(rel.Call.Args[0]).(*ssa.Extract)
		return ok && ex.Tuple == q && ex.Index == 0
	}
	return sameRef(q.Call.Args[0], rel.Call.Args[0])
}

// sameRef: a and b denote the same variable: the same value, or the same field of the same value.
func sameRef(a, b ssa.Value) bool {
	a, b = resolve(a), resolve(b)
	if a == b {
		return true
	}
	fa, ok1 := a.(*ssa.FieldAddr)
	fb, ok2 := b.(*ssa.FieldAddr)
	return ok1 && ok2 && fa.Field == fb.Field && sameRef(fa.X, fb.X)
}

// describe says what q, an acquiring call in fn, holds; takers are the functions that take a database connection.
func (a *analysis) describe(q *ssa.Call, fn *ssa.Function, takers []string) string {
	r := acquires[fullName(q.Call.StaticCallee())]
	at := a.at(q.Pos()) + " in " + name(fn)
	if !r.byValue {
		s := r.what
		if fa, ok := resolve(q.Call.Args[0]).(*ssa.FieldAddr); ok {
			s += " " + FieldName(fa)
		}
		return s + " locked at " + at
	}
	d := a.db()
	s := r.what + " from " + at + ": " + d.holding(r.what == "tx")
	others := slices.DeleteFunc(slices.Clone(takers), func(t string) bool { return t == name(fn) })
	if d.maxConns == 1 && len(others) > 0 {
		s += "; meanwhile " + strings.Join(others, ", ") + " wait for it"
	}
	return s
}

// connTakers are the functions in fns that take a database connection, sorted.
func (a *analysis) connTakers(fns map[*ssa.Function]bool) []string {
	var out []string
	for fn := range fns {
		if slices.ContainsFunc(a.fnEdges(fn), func(e edge) bool { return e.call != nil && takes[fullName(e.to)] }) {
			out = append(out, name(fn))
		}
	}
	slices.Sort(out)
	return out
}

// dbFacts are what the program's sql.Open and SetMaxOpenConns calls say about its database, when it opens one.
type dbFacts struct {
	opens    []string // where sql.Open is called
	maxConns int64    // SetMaxOpenConns's constant argument; 0: unknown or unlimited
	maxAt    string
	txlock   string // SQLite's _txlock DSN parameter: immediate or exclusive takes the write lock at BEGIN
}

var txlock = regexp.MustCompile(`_txlock=(\w+)`)

func (a *analysis) db() *dbFacts {
	if a.dbs != nil {
		return a.dbs
	}
	a.dbs = &dbFacts{}
	for fn := range ssautil.AllFunctions(a.prog) {
		if fn.Pkg == nil || !a.own[fn.Pkg] {
			continue
		}
		for _, e := range a.fnEdges(fn) {
			if e.call == nil {
				continue
			}
			switch fullName(e.to) {
			case "database/sql.Open":
				a.dbs.opens = append(a.dbs.opens, a.at(e.pos))
				for _, k := range consts(e.call.Args[1]) {
					if m := txlock.FindStringSubmatch(k); m != nil {
						a.dbs.txlock = m[1]
					}
				}
			case "(*database/sql.DB).SetMaxOpenConns":
				if n, ok := ConstInt(e.call.Args[1]); ok {
					a.dbs.maxConns, a.dbs.maxAt = n, a.at(e.pos)
				}
			}
		}
	}
	slices.Sort(a.dbs.opens)
	return a.dbs
}

// consts are the string constants v is built from (a DSN put together with +).
func consts(v ssa.Value) []string {
	switch x := v.(type) {
	case *ssa.Const:
		if s, ok := constString(x); ok {
			return []string{s}
		}
	case *ssa.BinOp:
		return append(consts(x.X), consts(x.Y)...)
	}
	return nil
}

// holding says what an open tx (or a conn) holds.
func (d *dbFacts) holding(tx bool) string {
	s := "a database connection"
	if d.maxConns == 1 {
		s = "the database's only connection"
	}
	if tx && (d.txlock == "immediate" || d.txlock == "exclusive") {
		s += " and SQLite's write lock"
	}
	return s
}

// resources describe the database the component's takers use, when the program opens one.
func (a *analysis) resources(takers []string) []string {
	d := a.db()
	if len(d.opens) == 0 || len(takers) == 0 {
		return nil
	}
	s := "database (sql.Open at " + strings.Join(d.opens, ", ") + "): "
	if d.maxConns > 0 {
		s += fmt.Sprintf("at most %d open connection%s (SetMaxOpenConns at %s)", d.maxConns, plural(d.maxConns), d.maxAt)
	} else {
		s += "no limit on open connections"
	}
	if d.txlock != "" {
		s += "; _txlock=" + d.txlock
		if d.txlock != "deferred" {
			s += ": BEGIN takes SQLite's write lock"
		}
	}
	return []string{s, "taken by " + strings.Join(takers, ", ")}
}

func plural(n int64) string {
	if n == 1 {
		return ""
	}
	return "s"
}
