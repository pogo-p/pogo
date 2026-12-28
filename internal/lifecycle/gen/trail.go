package gen

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"
	"strings"
	"time"
)

// A bug that rests on forgotten data is looked for again on the way it was found, with some of the data brought back:
// goroutines go on only from where they did, in that order. That says which of the data the bug goes away with.

// place is where a goroutine waits, and the call that is in.
type place struct{ at, in string }

// hop is a goroutine that goes on from a place to the next one it waits at, or ends; anywhere, if to is nowhere.
type hop struct {
	from, to place
	silent   bool // no other goroutine could tell
}

const ended = "ended" // where one that ended is, and what a goroutine's first function is in

var nowhere = place{}

// trail is a bug's way: hops in their order, or, for an endless loop, those there were, which come as often as they like.
type trail struct {
	hops []hop
	loop bool
}

func (o *outcome) trail() trail {
	t := trail{loop: strings.Contains(o.res.Bug.Msg, "a fair cycle ")}
	at := func(pc int) string {
		if pc == 0 {
			return ended
		}
		return o.model.Where[pc%waitStep]
	}
	on := -1 // the hop that isn't over
	for _, line := range o.trace() {
		_, s, _ := strings.Cut(line, " prints ")
		var g, n, lv, pc, in, silent int
		if k, _ := fmt.Sscanf(s, "step %d %d %d %d %d %d", &g, &n, &lv, &pc, &in, &silent); k == 6 {
			on = len(t.hops)
			t.hops = append(t.hops, hop{from: place{at(pc), at(in)}, silent: silent == 1})
		} else if k, _ := fmt.Sscanf(s, "now %d %d", &pc, &in); k == 2 && on >= 0 {
			t.hops[on].to, on = place{at(pc), at(in)}, -1
		}
	}
	return t
}

// along is m where goroutines keep to t, found in the model from. Where that one had no wait m's goes on as it likes.
func (m *Model) along(t trail, from *Model) string {
	ids := map[string]int{}
	id := func(s string) int {
		if ids[s] == 0 {
			ids[s] = len(ids) + 1
		}
		return ids[s]
	}
	var leaves, reaches []string
	add := func(to *[]string, f string, a ...any) {
		if s := fmt.Sprintf(f, a...); !slices.Contains(*to, s) {
			*to = append(*to, s)
		}
	}
	at := 0
	for _, h := range t.hops {
		if from.quiet[h.from.at] || from.quiet[h.from.in] {
			continue // may be a new wait there
		}
		next := at
		if !t.loop && !h.silent {
			next++
		}
		add(&leaves, "    if (i == %d && a == %d && b == %d) { return %d; }\n", at, id(h.from.at), id(h.from.in), next)
		to := ""
		if h.to != nowhere {
			to = fmt.Sprintf(" && (c < 0 || d < 0 || c == %d && d == %d)", id(h.to.at), id(h.to.in))
		}
		add(&reaches, "    if (i == %d && a == %d && b == %d%s) { return true; }\n", at, id(h.from.at), id(h.from.in), to)
		at = next
	}
	var w strings.Builder
	p := func(f string, a ...any) { fmt.Fprintf(&w, f+"\n", a...) }
	p("  fun trailing(): bool { return true; }")
	p("  fun leaves(i: int, a: int, b: int): int {\n    if (a < 0 || b < 0) { return i; }\n%s    return -1;\n  }", strings.Join(leaves, ""))
	p("  fun reaches(i: int, a: int, b: int, c: int, d: int): bool {\n    if (a < 0 || b < 0) { return true; }\n%s    return false;\n  }", strings.Join(reaches, ""))
	p("  fun line(pc: int): int {\n    if (pc == 0) { return %d; }\n    if (pc > %d) { pc = pc - %d; }", id(ended), waitStep, waitStep)
	was := map[string]bool{}
	for _, s := range from.Where {
		was[s] = true
	}
	by := map[int][]int{}
	for pc, s := range m.Where {
		if n := ids[s]; n > 0 && !from.quiet[s] {
			by[n] = append(by[n], pc)
		} else if !was[s] || from.quiet[s] {
			by[-1] = append(by[-1], pc)
		}
	}
	for _, n := range slices.Sorted(maps.Keys(by)) {
		slices.Sort(by[n])
		for pcs := range slices.Chunk(by[n], 20) {
			var or []string
			for _, pc := range pcs {
				or = append(or, fmt.Sprintf("pc == %d", pc))
			}
			p("    if (%s) { return %d; }", strings.Join(or, " || "), n)
		}
	}
	p("    return 0;\n  }")
	a, rest, _ := strings.Cut(string(m.P), "//TRAIL\n")
	_, b, _ := strings.Cut(rest, "//END\n")
	return a + w.String() + b
}

// retrace looks for the bug in o on its way with the data in kept.
func (s *solver) retrace(ctx context.Context, t *Part, kept []string, o *outcome, way trail, workers int) (*outcome, error) {
	if s.l.Time > 0 && time.Now().After(s.end) {
		return nil, errLate
	}
	b := &outcome{kept: kept, sites: o.sites, model: s.g.model(&t.only, o.sites, kept)}
	prog, err := parse(b.model.along(way, o.model))
	if err != nil {
		return nil, err
	}
	b.res = s.check(ctx, prog, "All", workers, 30000)
	return b, ctx.Err()
}

var errLate = errors.New("the time is over")

func (o *outcome) gone() bool {
	return o.res.Bug == nil || strings.Contains(o.res.Bug.Msg, "not apart: ")
}
