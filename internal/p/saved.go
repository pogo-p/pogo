package p

import "slices"

// The exhaustive search goes back to a state it saved instead of running the program again from the start.

// savedRun is a run before a scheduling choice.
type savedRun struct {
	machines []*situation // monitors first; each shared by every state its machine doesn't change in
	only     *machine
	holder   *machine
	world    *pureWorlds
	table    int
	hit      []bool
}

// paused says m waits inside a step.
func (p park) paused() bool { return p == preempted || p == turning || p == receiving }

// changes says m is about to differ from what was saved and hashed of it.
func (m *machine) changes() {
	if m.can = 0; m.r.dfs != nil {
		m.saved, m.hashes = nil, hashes{}
	}
}

// moves is changes for a machine whose code is about to run: it gets its own copy of what it shares with saved states.
func (m *machine) moves() {
	m.passed = 0
	if m.changes(); !m.lent {
		return
	}
	m.lent = false
	m.vars = shareClone(m.vars)
	m.frames = m.r.cloneAll(m.frames[:0], m.frames)
	Copy(m.move.payload)
}

// save is m as it is, the same one until m changes. m shares its frames and collections, and copies them before it writes.
func (m *machine) save() *situation {
	if m.saved == nil {
		s := m.situation
		s.inbox, s.frames = s.inbox[:len(s.inbox):len(s.inbox)], slices.Clone(s.frames)
		m.saved, m.lent = &s, true
	}
	return m.saved
}

func (m *machine) load(s *situation) {
	m.frames = append(m.frames[:0], s.frames...)
	own := m.frames
	m.situation, m.saved, m.lent = *s, s, true
	m.frames, m.can, m.at = own, 0, 0
}

// save makes s, which may have been another state's, r as it is.
func (r *run) save(s *savedRun) {
	ms := slices.Grow(s.machines[:0], len(r.monitors)+len(r.machines))
	for _, m := range r.monitors {
		ms = append(ms, m.save())
	}
	for _, m := range r.machines {
		ms = append(ms, m.save())
	}
	*s = savedRun{machines: ms, only: r.only, holder: r.holder, world: r.world, table: r.table, hit: append(s.hit[:0], r.hit...)}
}

// load makes r what s was, after steps of them.
func (r *run) load(s *savedRun, steps int) {
	r.machines = r.machines[:len(s.machines)-len(r.monitors)]
	i := 0
	for _, ms := range [][]*machine{r.monitors, r.machines} {
		for _, m := range ms {
			if m.saved != s.machines[i] {
				m.load(s.machines[i])
			}
			i++
		}
	}
	r.only, r.holder, r.world, r.table, r.steps = s.only, s.holder, s.world, s.table, steps
	r.bug, r.cut = nil, false
	copy(r.hit, s.hit)
}
