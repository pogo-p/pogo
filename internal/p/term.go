package p

import (
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"weak"
)

// A tnode is an SMT-LIB term, hash-consed as SMT solvers keep theirs: building an equal term again returns the same
// node, so terms compare with == and a subterm used many times is stored once. Bound variables are nodes of their
// own (as cvc5's), so scope never depends on names. Terms print as SMT-LIB only at the solver boundary, where a
// subterm used twice is let-bound (as Boogie's printer does).
type tnode struct {
	kind  nodeKind
	text  string   // an atom's text, an application's function, a variable's name, the quantifier
	args  []*tnode // an application's arguments; a binder's body last, after a let's values
	vars  []*tnode // a binder's variables
	sorts []string // a quantifier's variables' sorts; a variable's own, when known
	free  []*tnode // bound variables free in the term, by id
	id    uint64
}

type nodeKind uint8

const (
	atomNode  nodeKind = iota // a symbol or literal
	varNode                   // a bound variable
	appNode                   // (text args...)
	quantNode                 // (forall|exists ((v sort)...) body)
	letNode                   // (let ((v value)...) body)
)

var (
	ids       atomic.Uint64
	internMu  sync.Mutex
	termTable = map[string]weak.Pointer[tnode]{} // the garbage collector frees nodes no term uses
)

// intern is the node with key k, made by mk outside the lock if there is none.
func intern(k []byte, mk func() *tnode) *tnode {
	internMu.Lock()
	n := termTable[string(k)].Value() // no allocation for the lookup
	internMu.Unlock()
	if n != nil {
		return n
	}
	n, key := mk(), string(k)
	internMu.Lock()
	defer internMu.Unlock()
	if old := termTable[key].Value(); old != nil { // made meanwhile
		return old
	}
	n.id = ids.Add(1)
	termTable[key] = weak.Make(n)
	runtime.AddCleanup(n, func(key string) {
		internMu.Lock()
		defer internMu.Unlock()
		if termTable[key].Value() == nil {
			delete(termTable, key)
		}
	}, key)
	return n
}

// key appends n's identity to b: its kind, text, and its parts' ids.
func key(b []byte, kind nodeKind, text string, parts ...[]*tnode) []byte {
	b = append(append(b, byte(kind)), text...)
	for _, ps := range parts {
		b = append(b, 0)
		for _, p := range ps {
			b = strconv.AppendUint(append(b, ','), p.id, 36)
		}
	}
	return b
}

// atom is a symbol or literal.
func atom(text string) *tnode {
	var buf [64]byte
	return intern(key(buf[:0], atomNode, text), func() *tnode { return &tnode{kind: atomNode, text: text} })
}

// boundVar is a new bound variable printed as name: two calls are two variables.
func boundVar(name string) *tnode {
	n := &tnode{kind: varNode, text: name, id: ids.Add(1)}
	n.free = []*tnode{n}
	return n
}

// sortedVar is a bound variable that knows its sort, for axioms quantifying over the variables free in a term.
func sortedVar(name, sort string) *tnode {
	n := boundVar(name)
	n.sorts = []string{sort}
	return n
}

// app is the application of f to args.
func app(f string, args ...*tnode) *tnode {
	var buf [128]byte
	return intern(key(buf[:0], appNode, f, args), func() *tnode {
		return &tnode{kind: appNode, text: f, args: slices.Clone(args), free: freeIn(args, nil)}
	})
}

// quantPat is forall over vars, of sorts, in body, instantiated where pattern matches.
func quantPat(vars []*tnode, sorts []string, body, pattern *tnode) *tnode {
	return intern(key(nil, quantNode, "forall "+strings.Join(sorts, " "), vars, []*tnode{pattern, body}), func() *tnode {
		return &tnode{kind: quantNode, text: "forall", vars: slices.Clone(vars), sorts: slices.Clone(sorts),
			args: []*tnode{pattern, body}, free: freeIn([]*tnode{pattern, body}, vars)}
	})
}

// quant is forall or exists over vars, of sorts, in body.
func quant(q string, vars []*tnode, sorts []string, body *tnode) *tnode {
	return intern(key(nil, quantNode, q+" "+strings.Join(sorts, " "), vars, []*tnode{body}), func() *tnode {
		return &tnode{kind: quantNode, text: q, vars: slices.Clone(vars), sorts: slices.Clone(sorts), args: []*tnode{body},
			free: freeIn([]*tnode{body}, vars)}
	})
}

// let binds vars to vals in body.
func let(vars, vals []*tnode, body *tnode) *tnode {
	args := append(slices.Clone(vals), body)
	return intern(key(nil, letNode, "", vars, args), func() *tnode {
		free := freeIn([]*tnode{body}, vars)
		return &tnode{kind: letNode, text: "let", vars: slices.Clone(vars), args: args, free: freeIn(append(vals, &tnode{free: free}), nil)}
	})
}

// freeIn are the bound variables free in ns, less those bound, sorted by id.
func freeIn(ns []*tnode, bound []*tnode) []*tnode {
	if len(bound) == 0 { // commonly one part has free variables: share its slice
		var only []*tnode
		n := 0
		for _, x := range ns {
			if len(x.free) > 0 {
				only = x.free
				n++
			}
		}
		if n <= 1 {
			return only
		}
	}
	var out []*tnode
	for _, n := range ns {
		for _, v := range n.free {
			if !slices.Contains(bound, v) && !slices.Contains(out, v) {
				out = append(out, v)
			}
		}
	}
	slices.SortFunc(out, func(a, b *tnode) int { return cmpID(a.id, b.id) })
	return out
}

func cmpID(a, b uint64) int {
	switch {
	case a < b:
		return -1
	case a > b:
		return 1
	}
	return 0
}

// String prints n as SMT-LIB.
func (n *tnode) String() string {
	s, _ := n.print(0)
	return s
}

// print prints n, giving up once past limit bytes (0: no limit).
func (n *tnode) print(limit int) (s string, ok bool) {
	p := termPrinter{limit: limit}
	var b strings.Builder
	defer func() {
		if r := recover(); r != nil {
			if _, big := r.(tooBig); !big {
				panic(r)
			}
			s, ok = "", false
		}
	}()
	p.scope(&b, n)
	return b.String(), true
}

type tooBig struct{}

// termPrinter prints terms, naming bound variables and let-bound subterms uniquely.
type termPrinter struct {
	names map[*tnode]string
	bound map[*tnode]int // the variables of the binders being printed
	n     int            // names given: let-bound subterms and variables
	limit int            // bytes to print at most; 0: no limit
}

// scope prints body, a command's term or a binder's body: a non-atomic subterm it uses twice is let-bound here. As
// bound variables are unique, a name bound in an outer scope stays valid inside.
func (p *termPrinter) scope(b *strings.Builder, body *tnode) {
	if p.names == nil {
		p.names = map[*tnode]string{}
	}
	// subterms here: those whose variables are all bound by now, binder bodies included
	refs := map[*tnode]int{}
	seen := map[*tnode]bool{}
	var order []*tnode // postorder: a subterm before what uses it
	var walk func(n *tnode)
	walk = func(n *tnode) {
		if _, named := p.names[n]; named || n.kind == atomNode || n.kind == varNode {
			return
		}
		here := !slices.ContainsFunc(n.free, func(v *tnode) bool { return p.bound[v] == 0 })
		if here {
			if refs[n]++; refs[n] > 1 {
				return
			}
		} else if seen[n] {
			return
		}
		seen[n] = true
		for _, a := range n.args {
			walk(a)
		}
		if here {
			order = append(order, n)
		}
	}
	walk(body)
	shared := map[*tnode]bool{}
	for _, n := range order {
		if refs[n] > 1 && n != body {
			shared[n] = true
		}
	}
	// a let binds in parallel: a shared subterm goes one let deeper than the deepest shared one it uses, bodies of
	// binders included, as they print the names bound here
	memo := map[*tnode]int{}
	var under func(n *tnode) int // 1 + the deepest level of shared subterms n is or uses; 0: none
	under = func(n *tnode) int {
		if d, ok := memo[n]; ok {
			return d
		}
		if _, named := p.names[n]; named { // bound further out
			return 0
		}
		d := 0
		for _, a := range n.args {
			d = max(d, under(a))
		}
		if shared[n] {
			d++
		}
		memo[n] = d
		return d
	}
	var groups [][]*tnode
	for _, n := range order {
		if shared[n] {
			l := under(n) - 1
			for len(groups) <= l {
				groups = append(groups, nil)
			}
			groups[l] = append(groups[l], n)
		}
	}
	for _, g := range groups {
		b.WriteString("(let (")
		for i, n := range g {
			if i > 0 {
				b.WriteByte(' ')
			}
			p.n++
			name := "|@" + strconv.Itoa(p.n) + "|"
			b.WriteString("(" + name + " ")
			p.term(b, n) // named after: a group's values use only earlier groups' names
			b.WriteByte(')')
			p.names[n] = name
		}
		b.WriteString(") ")
	}
	p.term(b, body)
	for _, g := range groups {
		b.WriteByte(')')
		for _, n := range g { // out of scope
			delete(p.names, n)
		}
	}
}

// term prints n, using the names let-bound around it.
func (p *termPrinter) term(b *strings.Builder, n *tnode) {
	if name, ok := p.names[n]; ok {
		b.WriteString(name)
		return
	}
	switch n.kind {
	case atomNode:
		b.WriteString(n.text)
		return
	case varNode:
		b.WriteString(p.varName(n))
		return
	case appNode:
		if p.limit > 0 && b.Len() > p.limit {
			panic(tooBig{})
		}
		b.WriteString("(" + n.text)
		for _, a := range n.args {
			b.WriteByte(' ')
			p.term(b, a)
		}
		b.WriteByte(')')
		return
	case quantNode, letNode: // below
	}
	b.WriteString("(" + n.text + " (")
	for i, v := range n.vars {
		if i > 0 {
			b.WriteByte(' ')
		}
		b.WriteString("(" + p.varName(v) + " ")
		if n.kind == quantNode {
			b.WriteString(n.sorts[i])
		} else {
			p.term(b, n.args[i])
		}
		b.WriteByte(')')
	}
	b.WriteString(") ")
	if p.bound == nil {
		p.bound = map[*tnode]int{}
	}
	for _, v := range n.vars {
		p.bound[v]++
	}
	if n.kind == quantNode && len(n.args) == 2 { // with a pattern
		b.WriteString("(! ")
		p.scope(b, n.args[1])
		b.WriteString(" :pattern (")
		p.term(b, n.args[0])
		b.WriteString("))")
	} else {
		p.scope(b, n.args[len(n.args)-1])
	}
	for _, v := range n.vars {
		p.bound[v]--
	}
	b.WriteByte(')')
}

// varName is v's name, numbered in printing order: unique, and the same text for the same term in any query, so
// identical checks still dedup.
func (p *termPrinter) varName(v *tnode) string {
	if name, ok := p.names[v]; ok {
		return name
	}
	p.n++
	name := v.text
	if strings.HasSuffix(name, "|") {
		name = strings.TrimSuffix(name, "|") + "." + strconv.Itoa(p.n) + "|"
	} else {
		name += "." + strconv.Itoa(p.n)
	}
	p.names[v] = name
	return name
}

// term is an SMT-LIB term.
type term = *tnode

// con is the symbol sym(parts...) as a term.
func con(parts ...string) term { return atom(sym(parts...)) }

// isName says whether t is a symbol, literal or variable: naming it saves nothing.
func isName(t term) bool { return t.kind == atomNode || t.kind == varNode }

// texts prints each of ts.
func texts(ts []term) []string {
	out := make([]string, len(ts))
	for i, t := range ts {
		out[i] = t.String()
	}
	return out
}
