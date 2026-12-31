package p

import (
	"fmt"
	"slices"

	"github.com/pogo-p/pogo/internal/smt"
)

// WithSaves is o with an exhaustive search that keeps the last n states of a path saved; -1: none, so that every
// schedule runs from the start.
func WithSaves(o Options, n int) Options {
	o.saves = n
	return o
}

// Sharing is o with an exhaustive search that hands out choices after each schedule, as if a worker always waited: with
// one worker, always the same.
func Sharing(o Options) Options {
	o.shares = true
	return o
}

// SeenSet is the exhaustive search's record of explored states.
type SeenSet = seenSet

func NewSeenSet(live bool) *SeenSet { return &seenSet{live: live, ends: live} }

func (s *seenSet) Visit(fp uint64, steps int) bool {
	before, _, _ := s.visit(fp, steps)
	return before
}
func (s *seenSet) Finish(fp uint64, steps int) { s.finish(fp, steps) }
func (s *seenSet) Len() int                    { return s.len() }

// UnrollSizes are the printed sizes of the query unrolling 0 to depth steps of a world with one machine of each kind,
// every invariant a target: the bytes its size guard counts. Nil with no machines.
func UnrollSizes(prog *Program, depth int) (sizes []int, err error) {
	defer catch(&err)
	v := &verifier{prog: prog, s: newSorts(prog)}
	kinds := v.s.machines()
	if len(kinds) == 0 {
		return nil, nil
	}
	u := v.unroll(kinds, depth, prog.Proofs.Invariants)
	printed, hyps := 0, 0
	for d, ts := range u.targets { // one unrolling: each depth's size is its prefix's
		before := u.q.size
		for _, h := range u.q.hyps[hyps:u.marks[d].hyps] {
			u.q.print(h, Pos{})
		}
		hyps = u.marks[d].hyps
		for _, t := range ts {
			u.q.print(t.viol, t.at)
		}
		printed += u.q.size - before
		sizes = append(sizes, u.marks[d].size+printed)
	}
	return sizes, nil
}

// Checks are the obligations verify encodes for prog, and the distinct checks it sends the solver for them.
func Checks(prog *Program) (obligations, checks int, err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return 0, 0, err
	}
	v := &verifier{prog: prog, s: newSorts(prog)}
	var jobs []job
	for _, c := range cmds {
		for _, j := range v.jobs(c, nil) {
			obligations += len(j.q.obs)
			jobs = append(jobs, j)
		}
	}
	cs, _ := distinct(jobs, nil, nil)
	return obligations, len(cs), nil
}

// Scripts are prog's checks at unroll, each put together as solveOne does, and each obligation's script printed whole
// beside its check's.
func Scripts(prog *Program, unroll int) (whole, put [][]string, err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return nil, nil, err
	}
	v := &verifier{prog: prog, s: newSorts(prog), unrolls: unroll}
	for _, c := range cmds {
		jobs := v.jobs(c, nil)
		cs, refs := distinct(jobs, nil, nil)
		for ji, j := range jobs {
			for oi := range j.q.obs {
				whole, put = append(whole, j.q.scriptAs(oi, false)), append(put, cs[refs[ji][oi]].script())
			}
		}
	}
	return whole, put, nil
}

// Lowered is, per step of prog's first command whose loops the budget (MB) unrolls fewer times, why.
func Lowered(prog *Program, unroll, budget int) (lowered map[string]string, err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return nil, err
	}
	v := &verifier{prog: prog, s: newSorts(prog), unrolls: unroll, budget: budget << 20}
	lowered = map[string]string{}
	for _, j := range v.jobs(cmds[0], nil) {
		if j.unrollNote != "" {
			lowered[j.step] = j.unrollNote
		}
	}
	return lowered, nil
}

// Splits are the negated goal cases each split check of prog asserts, split in at most most cases, by its
// obligations' step and what.
func Splits(prog *Program, most int) (cases map[string][]string, err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return nil, err
	}
	v := &verifier{prog: prog, s: newSorts(prog)}
	cases = map[string][]string{}
	for _, c := range cmds {
		jobs := v.jobs(c, nil)
		cs, refs := distinct(jobs, nil, nil)
		for ji, j := range jobs {
			for oi, ob := range j.q.obs {
				k := &cs[refs[ji][oi]]
				if k.ob == nil {
					continue
				}
				k.most = most
				cs, _ := k.splits()
				for _, t := range cs {
					g, _ := not(t).print(maxTerm)
					cases[j.step+": "+ob.what] = append(cases[j.step+": "+ob.what], "(assert "+g+")")
				}
			}
		}
	}
	return cases, nil
}

// Leaner are the sizes of each step's query: whole, without the premises after the step, and without any.
func Leaner(prog *Program) (sizes [][3]int, err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return nil, err
	}
	v := &verifier{prog: prog, s: newSorts(prog)}
	for _, c := range cmds {
		cs, _ := distinct(v.jobs(c, nil), nil, nil)
		for _, k := range cs {
			if k.leaner(goalBefore) != nil {
				sizes = append(sizes, [3]int{len(k.script()), len(k.leaner(premiseBefore)), len(k.leaner(goalBefore))})
			}
		}
	}
	return sizes, nil
}

// ProbeCandidates counts the facts --probe tries for step, failing on the first that doesn't parse with the program.
func ProbeCandidates(prog *Program, step string) (int, error) {
	cs := prog.candidates(step)
	for _, c := range cs {
		if _, err := prog.with(c); err != nil {
			return 0, fmt.Errorf("%s: %w", c, err)
		}
	}
	return len(cs), nil
}

// KeptScripts are whole scripts of prog's checks that need no solver, how many of them only as a weaker assumption, and
// how many checks there are.
func KeptScripts(prog *Program) (scripts [][]string, weaker, checks int, err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return nil, 0, 0, err
	}
	v := prog.newVerifier(VerifyOptions{Unroll: 2})
	var jobs []job
	for _, c := range cmds {
		jobs = append(jobs, v.jobs(c, nil)...)
	}
	pures, axioms := v.globalDefs()
	prelude := append(v.s.prelude(pures, nil, false), assertAll(append(axioms, v.s.nullKind()...))...)
	cs, _ := distinct(jobs, nil, nil)
	for _, c := range cs {
		if !c.kept() {
			continue
		}
		scripts = append(scripts, slices.Concat(smt.Tuning(), []string{setLogic}, prelude, c.script()))
		if c.ob = nil; !c.kept() {
			weaker++
		}
	}
	return scripts, weaker, len(cs), nil
}

// Unknowing is what encoding prog's checks stops with if verify doesn't know which variables function fn of machine m changes
// from a receive on.
func Unknowing(prog *Program, m, fn string) (err error) {
	defer catch(&err)
	cmds, err := prog.commands(nil)
	if err != nil {
		return err
	}
	v := &verifier{prog: prog, s: newSorts(prog)}
	body := prog.MachineByID[m].Funs[fn].Body
	mod := v.modifiedIn(body, true)
	mod.fields = nil
	v.s.mods[modKey{body, true}] = mod
	for _, c := range cmds {
		v.jobs(c, nil)
	}
	return nil
}
