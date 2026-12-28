package p

import (
	"context"
	"slices"
	"sync"
)

// prio orders machines by priority, highest first, for PCT and POS: a machine is ranked when first enabled, below the
// first one, at random.
type prio struct {
	list []*machine
}

// rank stamps the machines enabled at step and ranks the new ones.
func (p *prio) rank(r *run, step int, enabled []*machine) {
	for _, m := range enabled {
		m.ready = step + 1
		if !m.ranked {
			m.ranked = true
			i := 0
			if len(p.list) > 0 {
				i = r.rng.IntN(len(p.list)) + 1
			}
			p.list = slices.Insert(p.list, i, m)
		}
	}
}

// top is the highest-priority machine enabled at step that ok accepts; nil: none.
func (p *prio) top(step int, ok func(*machine) bool) *machine {
	for _, m := range p.list {
		if m.ready == step+1 && (ok == nil || ok(m)) {
			return m
		}
	}
	return nil
}

// drop unranks the machines drop says, to be ranked again when next enabled.
func (p *prio) drop(drop func(*machine) bool) {
	p.list = slices.DeleteFunc(p.list, func(m *machine) bool {
		if drop(m) {
			m.ranked = false
			return true
		}
		return false
	})
}

// pct is P's PCT strategy: the enabled machine with the highest priority runs, and at each change point the machine
// on top drops to the lowest priority.
type pct struct {
	prio
	points map[int]bool
}

// newPCT places d change points among a schedule's first length steps.
func newPCT(r *run, d, length int) *pct {
	p := &pct{points: map[int]bool{}}
	for len(p.points) < min(d, length) {
		p.points[r.rng.IntN(length)] = true
	}
	return p
}

func (p *pct) next(r *run, step int, enabled []*machine) *machine {
	p.rank(r, step, enabled)
	if p.points[step] {
		delete(p.points, step)
		if len(enabled) == 1 { // no one to switch to: the change waits for a step that has
			later := step + 1
			for p.points[later] {
				later++
			}
			p.points[later] = true
		} else {
			top := p.top(step, nil)
			p.list = append(slices.DeleteFunc(p.list, func(m *machine) bool { return m == top }), top)
		}
	}
	return p.top(step, nil)
}

// pctLength is a schedule's length for placing PCT's change points: the longest of a few fixed random schedules.
// P learns it from the schedules run before, which a parallel search can't reproduce from one seed.
func (prog *Program) pctLength(ctx context.Context, t *TestDecl, o Options) int {
	var steps [10]int
	var wg sync.WaitGroup
	for i := range steps {
		wg.Go(func() {
			r := newRun(prog, uint64(i), false) //nolint:gosec // i is a small index
			r.ctx, r.pures = ctx, o.pures
			r.execute(t, o.MaxSteps)
			steps[i] = r.steps
		})
	}
	wg.Wait()
	return max(1, slices.Max(steps[:]))
}
