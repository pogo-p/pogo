package p

import (
	"context"
	"fmt"
	"slices"
	"strconv"
	"strings"
	"time"

	"golang.org/x/sync/errgroup"

	"github.com/pogo-p/pogo/internal/smt"
)

// Unsat cores: each proved obligation solved again with the invariants it assumes and its negated goal
// named, so the core says which premises a proof used, and whether its goal took part at all.

// coreGoal names an obligation's negated goal in its core.
const coreGoal = "goal"

// core is the names in the unsat core of cmds; nil when the solver doesn't refute them in time.
func core(ctx context.Context, bin string, prelude, cmds []string, timeout time.Duration) []string {
	s, err := smt.StartOnce(ctx, bin)
	if err != nil {
		return nil
	}
	defer func() { _ = s.Close() }()
	if err := s.SetTimeout(timeout); err != nil {
		return nil
	}
	if err := s.Do(slices.Concat(smt.CoreTuning(), smt.Tuning(), []string{setLogic}, prelude, cmds)...); err != nil {
		return nil
	}
	if r, err := s.Check(); err != nil || r != smt.Unsat {
		return nil
	}
	c, err := s.Ask("(get-unsat-core)")
	if err != nil || !c.IsList {
		return nil
	}
	out := []string{} // not nil: an empty core is a core
	for _, n := range c.List {
		out = append(out, bare(n.Atom))
	}
	return out
}

// cores reports, from the unsat cores of the proved obligations, the premises each fully proved command never
// used, the steps whose obligations hold without their goals (where the premises hold, they never run), and how
// many obligations the solver gave no core for.
func cores(ctx context.Context, bin string, prelude []string, cmds []vcmd, jobs []job, verdict func(ji, oi int) Verdict,
	o VerifyOptions) (unused, vacuous []string, missing int) {
	type key struct{ ji, oi int }
	var todo []key
	partial := make([]bool, len(cmds)) // an obligation not proved, or without a core: unused premises unknown
	for ji, j := range jobs {
		for oi, ob := range j.q.obs {
			switch {
			case verdict(ji, oi) != Proved:
				partial[j.cmd] = true
			case !ob.consistent:
				todo = append(todo, key{ji, oi})
			}
		}
	}
	byScript := map[string]int{} // identical checks solved once, as distinct does
	var scripts [][]string       // printed here: printing fills the query's caches
	of := make([]int, len(todo))
	for i, k := range todo {
		key := jobs[k.ji].q.scriptKey(k.oi, true)
		n, ok := byScript[key]
		if !ok {
			n = len(scripts)
			byScript[key] = n
			scripts = append(scripts, jobs[k.ji].q.scriptAs(k.oi, true))
		}
		of[i] = n
	}
	found := make([][]string, len(scripts))
	var g errgroup.Group
	g.SetLimit(max(1, o.Workers))
	for i := range scripts {
		g.Go(func() error {
			found[i] = core(ctx, bin, prelude, scripts[i], o.Timeout)
			return nil
		})
	}
	_ = g.Wait()
	used := make([]map[*Invariant]bool, len(cmds))
	lastIdle := -1 // the last job reported as never running
	for i, k := range todo {
		j, names := jobs[k.ji], found[of[i]]
		if names == nil {
			partial[j.cmd] = true
			missing++
			continue
		}
		if used[j.cmd] == nil {
			used[j.cmd] = map[*Invariant]bool{}
		}
		for _, n := range names {
			if h, ok := strings.CutPrefix(n, "h."); ok {
				if idx, err := strconv.Atoi(h); err == nil && j.q.prem[idx].inv != nil {
					used[j.cmd][j.q.prem[idx].inv] = true
				}
			}
		}
		if !slices.Contains(names, coreGoal) && lastIdle != k.ji {
			lastIdle = k.ji
			vacuous = append(vacuous, fmt.Sprintf("%s: %s: %s holds without its goal: where the hypotheses hold it never runs",
				j.q.obs[k.oi].at, cmds[j.cmd].name, j.step))
		}
	}
	for i, c := range cmds {
		if partial[i] || c.implied {
			continue
		}
		for _, p := range c.premises {
			if !used[i][p] && !slices.Contains(c.goals, p) { // a goal is there to be proved, used or not
				unused = append(unused, fmt.Sprintf("%s: premise %s", c.name, p.Name))
			}
		}
	}
	return unused, vacuous, missing
}
