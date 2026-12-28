package p

import (
	"slices"
	"strings"
)

// kept says c's goal follows from one of its assumptions alone, so that it needs no solver: it is that assumption, word
// for word, as a rule on what the step didn't write, or a weaker one, as most rules are once a message is received.
func (c check) kept() bool {
	goal, ok := strings.CutPrefix(c.negation, "(assert (not ")
	if ok && slices.Contains(c.hyps, "(assert "+goal[:len(goal)-1]) {
		return true
	}
	return c.ob != nil && slices.ContainsFunc(c.q.hyps[:len(c.hyps)], func(h term) bool { return follows(h, c.ob) })
}

// followsSteps bounds the pairs of terms follows compares: terms share subterms, and it visits each use.
const followsSteps = 20_000

// follows says h implies g, for a g that differs from h only in its bound variables and in sets that have more
// elements, each where that can only make g weaker. False where it can't tell.
func follows(h, g term) bool {
	f := weakening{vars: map[term]term{}, back: map[term]term{}, steps: followsSteps}
	return f.holds(h, g, up)
}

// A polarity is what must hold between two terms at a place in a formula, for the whole to be implied.
type polarity int

const (
	down polarity = iota - 1 // g's implies h's: under a not, or left of =>
	same                     // they are equal
	up                       // h's implies g's
)

// weakening is one comparison of an assumption with a goal.
type weakening struct {
	vars  map[term]term // the goal's bound variable for each of the assumption's
	back  map[term]term // and the other way
	steps int           // left
}

func (f *weakening) holds(h, g term, pol polarity) bool {
	if f.steps--; f.steps < 0 {
		return false
	}
	switch {
	case h == g && len(h.free) == 0:
		return true
	case h.kind != g.kind || h.text != g.text && h.kind != varNode || len(h.args) != len(g.args):
		return false
	case h.kind == varNode:
		return f.vars[h] == g
	case h.kind == quantNode:
		return f.bind(h, g) && f.holds(h.args[len(h.args)-1], g.args[len(g.args)-1], pol) // a pattern says nothing
	case h.kind != appNode:
		return false
	}
	switch h.text {
	case "and", "or":
		return f.all(h.args, g.args, pol)
	case "not":
		return f.holds(h.args[0], g.args[0], -pol)
	case "=>":
		return len(h.args) == 2 && f.holds(h.args[0], g.args[0], -pol) && f.holds(h.args[1], g.args[1], pol)
	case fSelect:
		if !f.holds(h.args[1], g.args[1], same) {
			return false
		}
		if pol == up && adds(h.args[0], g.args[0]) || pol == down && adds(g.args[0], h.args[0]) {
			return true
		}
		return f.holds(h.args[0], g.args[0], same)
	}
	return f.all(h.args, g.args, same)
}

func (f *weakening) all(hs, gs []term, pol polarity) bool {
	for i, h := range hs {
		if !f.holds(h, gs[i], pol) {
			return false
		}
	}
	return true
}

// bind takes g's bound variables for h's, false where they differ in sort or one already stands for, or is, another:
// a variable has one partner in the whole comparison, whatever the scopes.
func (f *weakening) bind(h, g term) bool {
	if !slices.Equal(h.sorts, g.sorts) {
		return false
	}
	for i, v := range h.vars {
		w := g.vars[i]
		if old, ok := f.vars[v]; ok && old != w {
			return false
		}
		if old, ok := f.back[w]; ok && old != v {
			return false
		}
		f.vars[v], f.back[w] = w, v
	}
	return true
}

// adds says set more is less with elements added.
func adds(less, more term) bool {
	for more != less {
		if more.kind != appNode || more.text != "store" || more.args[2] != smtTrue {
			return false
		}
		more = more.args[0]
	}
	return len(less.free) == 0 // else its variables are the assumption's, not the goal's
}
