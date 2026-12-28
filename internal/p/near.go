package p

import (
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

// A path through unrolled loops asserts thousands of definitions, of which most goals need the few around their own
// constants: near is a check with only those.

// nearSize is how many bytes of script get their nearest assumptions tried first.
const nearSize = 256 << 10

// nearSteps and nearLimit are how far from the goal near goes, a step more at a time, and how long each try takes:
// one that proves takes milliseconds.
const (
	nearSteps = 3
	nearLimit = time.Second
)

// constants are the query constants (query.fresh) each of a query's commands names, by number. Between rounds of solving
// more assumptions are printed, so asserts grows.
type constants struct {
	mu                   sync.Mutex
	decls, defs, asserts [][]int
}

// named are the constants of q's declarations, its definitions and its first n assumptions.
func (q *query) named(n int) (decls, defs, asserts [][]int) {
	cs := &q.consts
	cs.mu.Lock()
	defer cs.mu.Unlock()
	if cs.decls == nil {
		cs.decls, cs.defs = constantsOf(q.decls), constantsOf(q.defs)
	}
	if have := len(cs.asserts); have < n {
		cs.asserts = append(cs.asserts, constantsOf(q.asserts[have:n])...)
	}
	return cs.decls, cs.defs, cs.asserts[:n]
}

func constantsOf(cmds []string) [][]int {
	out := make([][]int, len(cmds))
	for i, c := range cmds {
		out[i] = constantsIn(c)
	}
	return out
}

func constantsIn(cmd string) (ns []int) {
	const prefix = "|v."
	for {
		_, rest, ok := strings.Cut(cmd, prefix)
		if !ok {
			return ns
		}
		num, _, _ := strings.Cut(rest, ".")
		if n, err := strconv.Atoi(num); err == nil && !slices.Contains(ns, n) {
			ns = append(ns, n)
		}
		cmd = rest
	}
}

// near is c's commands with only the assumptions near its goal, in up to nearSteps ever larger scripts: each adds the
// assumptions sharing a constant with those in the one before, and the first those naming none. None for a small check,
// a consistency check or a retry.
func (c check) near() (scripts [][]string) {
	if c.consistent || c.cmds != nil || bytesOf(c.q.decls)+bytesOf(c.q.defs)+bytesOf(c.hyps) < nearSize {
		return nil
	}
	declNs, defNs, hypNs := c.q.named(len(c.hyps))
	cmds, named := slices.Concat(c.q.defs, c.hyps), slices.Concat(defNs, hypNs)
	in, left := make([]bool, len(cmds)), len(cmds)
	reached := map[int]bool{}
	reach := func(ns []int) {
		for _, n := range ns {
			reached[n] = true
		}
	}
	reach(constantsIn(c.negation))
	for range nearSteps {
		var added []int
		for i, ns := range named {
			if !in[i] && (len(ns) == 0 || slices.ContainsFunc(ns, func(n int) bool { return reached[n] })) {
				in[i] = true
				added = append(added, i)
			}
		}
		if left -= len(added); left == 0 || len(added) == 0 && scripts != nil {
			break // the whole check, or the same script again
		}
		for _, i := range added {
			reach(named[i])
		}
		var script []string
		for i, d := range c.q.decls {
			if ns := declNs[i]; len(ns) == 0 || reached[ns[0]] {
				script = append(script, d)
			}
		}
		for i, cmd := range cmds {
			if in[i] {
				script = append(script, cmd)
			}
		}
		scripts = append(scripts, append(script, c.negation))
	}
	return scripts
}

func bytesOf(cmds []string) (n int) {
	for _, c := range cmds {
		n += len(c)
	}
	return n
}
