package gen

import (
	"fmt"
	"regexp"
	"strconv"
)

// step adds a step to the function being written.
func (g *gen) step(s string) int {
	g.steps = append(g.steps, s)
	g.in = append(g.in, g.now)
	return len(g.steps) - 1
}

// to is step n in the text of others, until merge has numbered them for good.
func to(n int) string { return fmt.Sprintf("@%d@", n) }

var (
	refs   = regexp.MustCompile(`@(\d+)@`)
	passes = regexp.MustCompile(`^fr\.pc = @(\d+)@; *$`)
)

// merge makes one of steps that do the same, and leaves out those that only go on to another. It returns what each became.
func (g *gen) merge(entries map[int]bool) func(int) int {
	as := make([]int, len(g.steps))
	for i := range as {
		as[i] = i
	}
	var rep func(n int) int
	rep = func(n int) int {
		if n >= waitStep {
			return rep(n-waitStep) + waitStep // one that waits only becomes another that does
		}
		if as[n] == n {
			return n
		}
		return rep(as[n])
	}
	number := func(s string) int {
		n, _ := strconv.Atoi(s)
		return n
	}
	for more := true; more; {
		more = false
		same := map[string]int{}
		for i, s := range g.steps {
			if as[i] != i || entries[i] || s == "" {
				continue
			}
			look := g.looks[i]
			if m := passes.FindStringSubmatch(s); m != nil && look == "" {
				if t := rep(number(m[1])); t != i {
					as[i], more = t, true
					continue
				}
			}
			s = refs.ReplaceAllStringFunc(s, func(r string) string {
				switch t := rep(number(r[1 : len(r)-1])); t {
				case i:
					return "@self@"
				case i + waitStep:
					return "@wait@"
				default:
					return to(t)
				}
			})
			k := fmt.Sprint(g.in[i], s, look, g.lives[i], g.lives[i+waitStep])
			if j, ok := same[k]; ok {
				as[i], more = j, true
			} else {
				same[k] = i
			}
		}
	}
	for i, s := range g.steps {
		if as[i] != i {
			g.steps[i] = ""
			delete(g.looks, i)
			delete(g.lives, i)
			delete(g.lives, i+waitStep)
			continue
		}
		g.steps[i] = refs.ReplaceAllStringFunc(s, func(r string) string { return strconv.Itoa(rep(number(r[1 : len(r)-1]))) })
	}
	return rep
}
