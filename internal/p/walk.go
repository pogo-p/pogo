package p

import (
	"math/rand/v2"
	"slices"
)

const (
	walksAfter = 100000 // schedules: a search that ends before them needs no walks
	walkSteps  = 50000  // of all walks together, about a second's
)

// walker is what random walks have found so far.
type walker struct {
	rng  *rand.Rand
	seen map[uint64]bool // states
	// ways lead to the first state with each situation of a machine kind; walks start there, all kinds alike, or most would
	// end in the many ways a start can fail.
	ways   [][][]branch
	kinds  map[*MachineDecl]int // index in ways
	growth growth
}

// walk runs random schedules, for the easy bugs a depth-first search comes to late, and to see all of the program: the
// search varies only the end of its first schedules.
func (s *search) walk() {
	w := &walker{seen: map[uint64]bool{}, kinds: map[*MachineDecl]int{}}
	d := s.newDFS(s.seed)
	d.walk = w
	for i, steps := uint64(0), 0; steps < walkSteps && !s.done(); i++ {
		w.rng = rand.New(rand.NewPCG(i, 0)) //nolint:gosec // schedules, not secrets
		d.trail, d.script = nil, nil        // ways keep the last walk's trail
		if i%8 > 0 && len(w.ways) > 0 {     // else from the start
			ways := w.ways[w.rng.IntN(len(w.ways))]
			d.script = values(nil, ways[w.rng.IntN(len(ways))])
		}
		r := s.newRun(d)
		r.ctx, r.failCut = s.ctx, false
		if r.execute(s.t, min(s.o.MaxSteps, walkSteps-steps)); r.bug != nil {
			s.halt(s.replay(values(nil, d.trail), d.seed, r.bug, r.steps+1, 0))
			break
		}
		steps += r.steps + 1
	}
	s.growth = w.growth // read once the workers are done
}

// wander picks the machine to move at random, noting the state if it is new.
func (d *dfs) wander(r *run, enabled []*machine) *machine {
	w := d.walk
	if fp, _ := d.identify(r); !w.seen[fp] {
		w.seen[fp] = true
		for _, k := range w.growth.note(r) {
			w.way(k, slices.Clip(d.trail))
		}
	}
	d.path, d.at = append(d.path[:0], pathStep{}), 1
	return d.pick(r, idsOf(enabled))
}

func (w *walker) way(k *MachineDecl, way []branch) {
	i, ok := w.kinds[k]
	if !ok {
		i = len(w.ways)
		w.kinds[k], w.ways = i, append(w.ways, nil)
	}
	w.ways[i] = append(w.ways[i], way)
}
