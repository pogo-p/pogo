package p

import (
	"cmp"
	"hash/maphash"
	"math"
	"slices"
	"strings"
)

// Growth is how much the states reached by a search that didn't finish differ in a machine kind.
type Growth struct {
	Machine string
	Pos     Pos
	// Situations is how many, equally common, would tell the states apart as well as this kind's do. A situation is a state
	// with its variables and queue, those of all the kind's machines together.
	Situations float64
}

// mirrorsMark, a comment on a line of its own followed by a machine's name, says that machine only keeps track of the
// others, so what it is in says nothing about what makes a search grow.
const mirrorsMark = "//pogo:mirrors "

const growthLeast = 100 // with fewer states looked at, nothing is said

// growth is, over the states random walks came to, how often each machine kind was in each of its situations.
type growth struct {
	states int
	seen   map[*MachineDecl]map[uint64]int
	blind  []int // zeros: machines are told apart by nothing but their kind
}

// note counts r's state; fresh are the kinds it finds in a situation not seen before.
func (g *growth) note(r *run) (fresh []*MachineDecl) {
	if n := len(r.machines) + 1; len(g.blind) < n {
		g.blind = make([]int, n)
	}
	now := map[*MachineDecl][]byte{}
	var kinds []*MachineDecl // in an order that is the same in every run
	for _, m := range r.machines {
		if !r.prog.mirrors[m.decl.Name] {
			if now[m.decl] == nil {
				kinds = append(kinds, m.decl)
			}
			now[m.decl] = m.appendAs(now[m.decl], g.blind)
		}
	}
	g.states++
	for _, k := range kinds {
		if g.add(k, maphash.Bytes(r.dfs.seed, now[k])) {
			fresh = append(fresh, k)
		}
	}
	return fresh
}

func (g *growth) add(k *MachineDecl, situation uint64) (fresh bool) {
	if g.seen == nil {
		g.seen = map[*MachineDecl]map[uint64]int{}
	}
	if g.seen[k] == nil {
		g.seen[k] = map[uint64]int{}
	}
	fresh = g.seen[k][situation] == 0
	g.seen[k][situation]++
	return fresh
}

// kinds are those in more than one situation, the most first.
func (g *growth) kinds() []Growth {
	if g.states < growthLeast {
		return nil
	}
	var out []Growth
	for k, in := range g.seen {
		if n := g.spread(in); n >= 1.5 {
			out = append(out, Growth{k.Name, k.Pos, n})
		}
	}
	slices.SortFunc(out, func(a, b Growth) int {
		return cmp.Or(cmp.Compare(b.Situations, a.Situations), strings.Compare(a.Machine, b.Machine))
	})
	return out
}

// spread is e to the entropy of a kind's situations; having no machine of the kind is one.
func (g *growth) spread(in map[uint64]int) float64 {
	h, without := 0.0, g.states
	add := func(n int) {
		if n > 0 {
			share := float64(n) / float64(g.states)
			h -= share * math.Log(share)
		}
	}
	for _, n := range in {
		add(n)
		without -= n
	}
	add(without)
	return math.Exp(h)
}
