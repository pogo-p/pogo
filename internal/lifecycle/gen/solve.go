package gen

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"golang.org/x/sync/errgroup"

	"github.com/pogo-p/pogo/internal/p"
)

// Limits bound a search; 0 is none.
type Limits struct {
	Workers    int
	Memory     uint64        // bytes on the heap, of all searches together
	Goroutines int           // of one kind at once, where nothing says how many there are; 0: 2, and more where that is little work
	Requests   int           // to a server at once; 0: 2
	Time       time.Duration // for all of it
	Log        func(string, ...any)
	Keep       []string                              // data in the model from the start
	From       [][]byte                              // written before: the search starts where theirs ended, if the models are still the same
	Round      func(n int, m *Model, trace []string) // each round's model, and the checker's trace of what it found
}

// The kinds of a Verdict, the best first.
const (
	Proven   = "PROVEN"
	Limited  = "LIMITED"  // nothing found, though there may be more of something than the search had
	Tested   = "TESTED"   // nothing found, and the search didn't finish
	CantTell = "CANTTELL" // it comes to something that isn't understood
	Possible = "POSSIBLE" // a bug if what isn't known is so
	Bug      = "BUG"
)

// finding is how a search ended, and what it found.
type finding struct {
	Kind  string
	Why   string
	Trace []string
	Story Story
}

// Verdict is what the checker found out about a program.
type Verdict struct {
	finding
	States int // of the last round of each part
	Rounds int
	Limits []string // what there may be more of than the search had
	Parts  []*Part
	None   bool   // no goroutine has work that main could leave, so nothing was searched: see Workers
	joined []site // whose goroutines stay in the models
	most   int    // goroutines of one kind at once
	work   bool   // of the test Workers
}

// Took is what the verdict takes for granted: calls that return, loops that end.
func (v *Verdict) Took() []string {
	var all []string
	for _, t := range v.Parts {
		if t.Model != nil {
			all = append(all, t.Model.Took...)
		}
	}
	slices.Sort(all)
	return slices.Compact(all)
}

// Part is the search of all that main and the goroutines joined do, with the ones started at one site besides.
type Part struct {
	finding
	Name   string
	States int
	Kept   []string // the data brought back
	had    []string // what the last search had of it: a bug may be found with more
	Model  *Model
	only   site
	solved string   // with what, see key
	joined int      // how many sites were joined in the last search
	exits  bool     // its goroutine, or one it starts, may end the process
	stop   func()   // its search is not needed
	ready  func()   // main's part: it won't bring back more, so the others can start
	maybe  *finding // a bug that needs some goroutine to have ended, before that was joined to find out
	redo   bool     // start again with what main's part brought back
	relies bool     // its goroutines may need the end of one left out to end themselves, or main went on by one without them
	limits []string // what there may be more of than it had
	short  bool     // memory ran out, which all searches side by side share
	unused bool     // main never comes to its site
	first  *Model   // that resume made to compare with the file
	made   string   // first's key
	left   []site   // main's part: those whose goroutines it left out
}

// is makes kind t's verdict, for what was found in its model, if anything.
func (t *Part) is(kind string, b *p.Bug) {
	t.finding = finding{Kind: kind}
	if b != nil {
		t.finding = finding{kind, b.Msg, t.Model.story(b.Trace), StoryOf(string(t.Model.P), b.Msg, b.Trace)}
	}
}

// story is a trace in the program's lines, and more of how the model came there.
func (m *Model) story(trace []string) []string {
	var out []string
	for _, l := range trace {
		if _, s, ok := strings.Cut(l, " prints "); ok {
			var g, n, lv, pc, at int
			if k, _ := fmt.Sscanf(s, "step %d %d %d %d", &g, &n, &lv, &pc); k == 4 {
				s = fmt.Sprintf("goroutine %d of %d, level %d, goes on from%s", g, n, lv, m.Where[pc%waitStep])
			} else if k, _ := fmt.Sscanf(s, "reads %d", &at); k == 1 {
				s = "reads the forgotten " + m.Forgot[at-1]
			} else if k, _ := fmt.Sscanf(s, "rests on %d", &at); k == 1 && at > 0 {
				s = "rests on the forgotten " + m.Forgot[at-1]
			} else if k, _ := fmt.Sscanf(s, "relies on %d", &at); k == 1 {
				s = "goes on because the goroutine started at " + m.starts[at] + " has ended"
			} else if k, _ := fmt.Sscanf(s, "STACK %d", &at); k == 1 {
				s = "    in" + m.Where[at%waitStep]
			} else if k, _ := fmt.Sscanf(s, "lost under %d", &at); k == 1 {
				s = "    and this isn't done" + m.Where[at%waitStep]
			} else if pc, what, ok := panics(s); ok {
				s = "panics: " + what + m.Where[pc%waitStep]
			}
			out = append(out, "  "+s)
		} else if _, s, ok := strings.Cut(l, " announces "); ok {
			out = append(out, "  "+s)
		} else if strings.Contains(l, "error:") {
			out = append(out, "  "+l)
		}
	}
	return slices.Compact(out)
}

// outcome is one search of a part's model.
type outcome struct {
	model *Model
	res   p.Result
	kept  []string
	sites []site // those joined
	took  time.Duration
}

func (o *outcome) trace() []string {
	if o.res.Bug == nil {
		return nil
	}
	return o.res.Bug.Trace
}

// loop is the part of the trace the bug is in: an endless loop, or all of it.
func (o *outcome) loop() []string {
	if round := cycle(o.res.Bug.Msg, o.trace()); round != nil {
		return round
	}
	return o.trace()
}

// rests are the forgotten data that lines of o's trace rest on, the last first.
func (o *outcome) rests(lines []string) []string {
	var out []string
	more := false // it rested on something read before
	for _, line := range slices.Backward(lines) {
		_, s, _ := strings.Cut(line, " prints ")
		var n int
		if k, _ := fmt.Sscanf(s, "rests on %d", &n); k == 0 {
			if k, _ := fmt.Sscanf(s, "reads %d", &n); k == 0 || !more {
				continue
			}
		}
		if n == 0 {
			more = true
		} else {
			out = union(out, o.model.Forgot[n-1])
		}
	}
	return out
}

// asks is what the loop the bug is in rests on, or else the way there, but for what is known.
func (o *outcome) asks(known []string) []string {
	for _, lines := range [][]string{o.loop(), o.trace()} {
		if ks := slices.DeleteFunc(o.rests(lines), func(k string) bool { return slices.Contains(known, k) }); len(ks) > 0 {
			return ks
		}
	}
	return nil
}

// relied are the sites of the goroutines left out whose end the bug needs.
func (o *outcome) relied() []site {
	var out []site
	for _, line := range o.trace() {
		_, s, _ := strings.Cut(line, " prints ")
		var n int
		if k, _ := fmt.Sscanf(s, "relies on %d", &n); k == 1 {
			out = union(out, o.model.sites[n])
		}
	}
	return out
}

// places are where the goroutines of the bug were: an endless loop's waits, or what they were stuck at.
func (o *outcome) places() map[string]bool {
	out := map[string]bool{}
	endless := strings.Contains(o.res.Bug.Msg, "a fair cycle through ")
	for _, line := range o.loop() {
		_, s, _ := strings.Cut(line, " prints ")
		var g, n, lv, pc int
		if k, _ := fmt.Sscanf(s, "step %d %d %d %d", &g, &n, &lv, &pc); k == 4 && endless {
			out[o.model.Where[pc%waitStep]] = true
			continue
		}
		for _, f := range []string{"stuck at %d", "lost under %d", "panics at %d:"} {
			if k, _ := fmt.Sscanf(s, f, &pc); k == 1 {
				out[o.model.Where[pc%waitStep]] = true
			}
		}
	}
	return out
}

// same: two bugs are about the same thing.
func (o *outcome) same(b *outcome) bool {
	kind := func(o *outcome) string {
		m, _, _ := strings.Cut(o.res.Bug.Msg, "a fair cycle through ")
		if i := strings.Index(m, ": "); i > 0 && strings.HasPrefix(m, "m.p:") {
			m = m[i:]
		}
		return m
	}
	x, y := o.places(), b.places()
	both := 0
	for k := range x {
		if y[k] {
			both++
		}
	}
	return kind(o) == kind(b) && 2*both >= len(x)+len(y)-both
}

// solver is one Solve.
type solver struct {
	g   *Program
	l   Limits
	end time.Time

	one    sync.Mutex // one part at a time finds out what to bring back: the next may need the same
	mu     sync.Mutex // the fields below, and g
	v      *Verdict
	joined []site
	found  []site // those only the data of all parts together brings into the model, see missed
	parts  map[site]*Part

	resumed bool // the parts are as the files say, see resume
	bound   int  // schedules of a search, 0: any number
}

// Solve checks the program's model part by part. What was left out is brought back for as long as a bug rests on it.
func (g *Program) Solve(ctx context.Context, l Limits) (*Verdict, error) {
	if l.Log == nil {
		l.Log = func(string, ...any) {}
	}
	l.Workers = max(1, l.Workers)
	s := &solver{g: g, l: l, end: time.Now().Add(l.Time), parts: map[site]*Part{}}
	var v *Verdict
	g.requests, g.most = cmp.Or(l.Requests, requests), cmp.Or(l.Goroutines, goroutines)
	s.resume(l.From)
	tried := s.resumed // with more goroutines too, if they are few there
	if g.g.work && !g.model(&site{}, nil, nil).leaves {
		return &Verdict{Kind: Proven, None: true}, nil
	}
	for ; ; g.most *= 4 {
		s.v = &Verdict{most: g.most, work: g.g.work}
		if v != nil {
			s.v.Rounds = v.Rounds
		}
		if err := s.solveAll(ctx); err != nil {
			return s.v, err
		}
		if v != nil && s.v.Kind == Tested {
			v.Rounds = s.v.Rounds
			return v, nil // what was found with fewer
		}
		v = s.v
		if v.Kind != Limited || tried || l.Goroutines > 0 || g.most > 4 || v.States > raise || !slices.Contains(v.Limits, manyGoroutines) && !slices.Contains(v.Limits, manyRequests) {
			return v, nil
		}
		s.bound = extra
		for i, t := range v.Parts { // v's own, as the next search goes on with t
			was := *t
			v.Parts[i] = &was
		}
		for _, t := range s.parts {
			t.Kind = ""
		}
	}
}

// raise is how small a search is that is done again with more goroutines of one kind, each search for up to extra schedules.
const raise, extra = 1000, 30_000

func (s *solver) solveAll(ctx context.Context) error {
	for {
		again, err := s.all(ctx)
		s.resumed = false
		if err != nil {
			return err
		}
		if s.worst(); s.v.Kind == Bug || s.v.Kind == Possible {
			for _, t := range s.v.Parts { // the process may be gone before the bug
				if t.exits && !t.unused && !slices.Contains(s.joined, t.only) {
					s.join(t.only)
					again = true
				}
			}
		}
		if !again {
			break
		}
		if s.l.Time > 0 && time.Now().After(s.end) { // what was found may still turn out otherwise
			for _, t := range s.v.Parts {
				t.is(Tested, nil)
			}
			break
		}
	}
	s.v.joined = s.joined
	s.v.Parts = slices.DeleteFunc(s.v.Parts, func(t *Part) bool { return t.unused })
	if s.worst(); s.v.Kind == Possible || s.v.Kind == CantTell {
		for _, t := range s.v.Parts {
			if t.Model != nil && (t.Kind == Proven || t.Kind == Limited || t.Kind == Tested) { // time may be up before its first search
				if err := s.sure(ctx, t); err != nil {
					return err
				}
			}
		}
		s.worst()
	}
	for _, t := range s.v.Parts {
		s.v.States += t.States
		s.v.Limits = union(s.v.Limits, t.limits...)
	}
	return nil
}

// worst makes the worst any part came to the verdict. A part that came to nothing may hide anything.
func (s *solver) worst() {
	rank := []string{Proven, Limited, Tested, CantTell, Possible, Bug} // "" is before all
	s.v.finding = finding{}
	for _, t := range s.v.Parts {
		f := t.finding
		if t.maybe != nil && (f.Kind == Tested || f.Kind == CantTell) {
			f = *t.maybe
		}
		if f.Kind == "" && !t.unused {
			f.Kind, f.Why = CantTell, "can't tell: no verdict on "+t.Name
		}
		if slices.Index(rank, f.Kind) > slices.Index(rank, s.v.Kind) {
			s.v.finding = f
		}
	}
}

// whole: the search went over everything.
func whole(r p.Result) bool { return r.Complete && r.Cut == 0 }

// broken is how the model itself failed, "" if it didn't: the search says nothing about the program then.
func broken(r p.Result) string {
	if r.Bug == nil || strings.Contains(r.Bug.Msg, "assertion failed") || strings.HasPrefix(r.Bug.Msg, "liveness: ") {
		return ""
	}
	return "can't tell: the model stopped: " + r.Bug.Msg
}

// sure looks for a bug that rests on nothing left out: a part ends before what its goroutine leaves for main to find.
func (s *solver) sure(ctx context.Context, t *Part) error {
	prog, err := parse(string(t.Model.P))
	if err != nil {
		return err
	}
	if b := s.check(ctx, prog, "Shutdown", s.l.Workers, 0); b.Bug != nil && broken(b) == "" {
		t.is(Bug, b.Bug)
	}
	return nil
}

// all checks each part; again: a goroutine left out turned out to matter to others. That may also be what keeps a bug
// found in one part from being one, so the others are checked all the same.
func (s *solver) all(ctx context.Context) (again bool, err error) {
	ctx, stop := context.WithCancel(ctx)
	defer stop()
	main := s.part(site{})
	s.v.Parts = []*Part{main}
	near := s.model(main, s.joined, main.Kept).near
	for _, o := range s.found {
		if !slices.Contains(s.joined, o) {
			near = union(near, o)
		}
	}
	for _, o := range near {
		s.v.Parts = append(s.v.Parts, s.part(o))
	}
	// main's part first: the others start with what it brings back
	head, begun := context.WithCancel(ctx)
	if s.l.Time > 0 {
		head, begun = context.WithTimeout(ctx, s.l.Time/4)
	}
	defer begun()
	main.ready = begun
	var g errgroup.Group
	g.SetLimit(s.l.Workers)
	parts := map[*Part]context.Context{}
	for _, t := range s.v.Parts {
		parts[t], t.stop = context.WithCancel(ctx)
		defer t.stop()
	}
	for _, t := range s.v.Parts {
		part := parts[t]
		g.Go(func() error {
			if t != main {
				<-head.Done()
				if !s.resumed {
					s.mu.Lock()
					t.Kept = union(t.Kept, main.Kept...)
					s.mu.Unlock()
				}
			}
			if part.Err() != nil && !t.redo {
				return nil
			}
			more, err := false, error(nil)
			if t.Kind == "" || t.solved != s.key(t) {
				t.Kind, t.solved = "", ""
				if more, err = s.solve(part, t); part.Err() == nil { // else it was stopped on the way
					t.solved = t.key(s.g.most)
				}
			}
			if t == main {
				defer begun()
			}
			if s.mu.Lock(); t.redo && ctx.Err() == nil {
				t.redo, t.Kept = false, slices.Clone(main.Kept)
				s.mu.Unlock()
				if more, err = s.solve(ctx, t); ctx.Err() == nil {
					t.solved = t.key(s.g.most)
				}
			} else {
				s.mu.Unlock()
			}
			if more || err != nil {
				stop()
			} else if t == main && (t.Kind == Proven || t.Kind == Limited) {
				s.mu.Lock()
				for _, o := range s.v.Parts[1:] {
					if slices.Contains(t.Model.sites, o.only) && !slices.Contains(t.left, o.only) {
						o.unused = true
						o.stop()
					} else if slices.ContainsFunc(t.Kept, func(k string) bool { return !slices.Contains(o.Kept, k) }) && o.Kind == "" && !s.resumed {
						o.redo = true
						o.stop()
					}
				}
				s.mu.Unlock()
			}
			s.mu.Lock()
			defer s.mu.Unlock()
			again = again || more
			return err
		})
	}
	if err = g.Wait(); again || err != nil || ctx.Err() != nil {
		return again, err
	}
	for _, t := range s.v.Parts { // each alone
		if len(s.v.Parts) > 1 && t.short && !t.unused {
			runtime.GC()
			if again, err = s.solve(ctx, t); again || err != nil || ctx.Err() != nil {
				return again, err
			}
		}
	}
	if s.missed() {
		return true, nil
	}
	if s.g.g.work { // one that never ends keeps main from returning
		return false, nil
	}
	return s.circle(ctx)
}

// missed: a goroutine left out changes a place that another part looks at only with what it brought back, so its own part has
// to have that too, to find out whether others can tell.
func (s *solver) missed() (again bool) {
	parts := slices.DeleteFunc(slices.Clone(s.v.Parts), func(t *Part) bool { return t.unused })
	var all []string
	for _, t := range parts {
		all = union(all, slices.Concat(t.Kept, t.had)...)
	}
	m := s.g.model(&site{}, s.joined, all)
	for _, o := range m.near {
		if slices.ContainsFunc(s.v.Parts, func(t *Part) bool { return t.only == o && t.unused }) {
			continue
		}
		if !slices.ContainsFunc(parts, func(t *Part) bool { return t.only == o }) { // with less data its part may not have it either
			t := s.part(o)
			t.Kept, s.found, again = union(t.Kept, all...), append(s.found, o), true
			continue
		}
		t := s.parts[o]
		was := len(t.Kept)
		for _, u := range parts {
			if u != t && u.Model != nil && slices.ContainsFunc(m.writes[o], func(k string) bool { return slices.Contains(u.Model.Kept, "place "+k) }) {
				t.Kept = union(t.Kept, u.had...)
			}
		}
		again = again || len(t.Kept) > was
	}
	return again
}

// key is what a part's search depended on, or would now.
func (t *Part) key(most int) string {
	return fmt.Sprint(most, t.joined, slices.Sorted(slices.Values(t.Kept)))
}

func (s *solver) key(t *Part) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return (&Part{joined: len(s.joined), Kept: t.Kept}).key(s.g.most)
}

func (s *solver) part(o site) *Part {
	t := s.parts[o]
	if t == nil {
		t = &Part{Name: s.g.at(o), only: o, Kept: slices.Clone(s.l.Keep)}
		s.parts[o] = t
	}
	t.unused, t.redo = false, false
	return t
}

func (s *solver) check(ctx context.Context, prog *p.Program, test string, workers, most int) p.Result {
	o := p.DefaultOptions()
	o.Schedules, o.Exhaustive, o.Workers, o.SearchMemory = cmp.Or(most, s.bound), true, max(1, workers), s.l.Memory
	if s.l.Time > 0 {
		o.Timeout = max(time.Until(s.end), time.Second)
	}
	return prog.Check(ctx, prog.Test(test), o)
}

// model is that of a part, with the sites joined and the data kept.
func (s *solver) model(t *Part, joined []site, kept []string) *Model {
	if t.made != "" && t.made == (&Part{joined: len(joined), Kept: kept}).key(s.g.most) {
		return t.first
	}
	return s.g.model(&t.only, joined, kept)
}

// look checks a part's model with the data in kept brought back; most: schedules, 0 is any number.
func (s *solver) look(ctx context.Context, t *Part, kept []string, workers, most int) (*outcome, error) {
	s.mu.Lock()
	joined := slices.Clone(s.joined)
	s.mu.Unlock()
	o := &outcome{kept: kept, sites: joined, model: s.model(t, joined, kept)}
	prog, err := parse(string(o.model.P))
	if err != nil {
		return nil, err
	}
	began := time.Now()
	o.res = s.check(ctx, prog, "All", workers, most)
	o.took = time.Since(began)
	return o, nil
}

// better is how much less of the bug in o is left in b: 0 it is still there, 1 there is another, 2 none was found so far,
// 3 there is none within the limits, 4 none.
func better(o, b *outcome) int {
	switch {
	case b.res.Bug == nil && whole(b.res):
		if len(limits(b.res)) > 0 {
			return 3
		}
		return 4
	case b.gone():
		return 2
	case !o.same(b):
		return 1
	}
	return 0
}

// try checks a part with each of the data in kepts brought back, side by side. The best is what the bug in o goes away
// with, for the longest where several look the same.
func (s *solver) try(ctx context.Context, t *Part, o *outcome, kepts [][]string) (best int, out *outcome, err error) {
	outs := make([]*outcome, len(kepts))
	left := make([]int, len(kepts))
	for i := range left {
		left[i] = i
	}
	for most := o.res.Schedules + 2000; ; most *= 4 {
		var g errgroup.Group
		g.SetLimit(s.l.Workers)
		for _, i := range left {
			g.Go(func() (err error) {
				outs[i], err = s.look(ctx, t, kepts[i], max(1, s.l.Workers/len(left)), most)
				return err
			})
		}
		if err := g.Wait(); err != nil || ctx.Err() != nil {
			return 0, nil, err
		}
		for _, i := range left {
			s.log("    with %s: %d, %d states, %d schedules", kepts[i][len(kepts[i])-1:], better(o, outs[i]), outs[i].res.States, outs[i].res.Schedules)
		}
		how := 0
		var same []int
		for _, i := range left {
			if h := better(o, outs[i]); h > how {
				how, same = h, []int{i}
			} else if h == how {
				same = append(same, i)
			}
		}
		switch {
		case how > 2: // the smallest
			best = slices.MinFunc(same, func(a, b int) int { return outs[a].res.States - outs[b].res.States })
		case how == 2 && len(same) > 1 && most < 40000:
			left = same
			continue
		case how < 2 && len(left) < len(kepts): // all looked good for a while
			best = slices.MaxFunc(left, func(a, b int) int { return outs[a].res.Schedules - outs[b].res.Schedules })
		default:
			best = same[0]
		}
		return best, outs[best], nil
	}
}

// refine finds data to bring back that o's bug goes away with: as few as it can. If there is none, out is the bug with all of it.
func (s *solver) refine(ctx context.Context, t *Part, o *outcome) (out *outcome, err error) {
	s.one.Lock()
	defer s.one.Unlock()
	began := time.Now()
	way := o.trail()
	with := func(workers int, add []string) (*outcome, error) {
		return s.retrace(ctx, t, append(slices.Clone(t.Kept), add...), o, way, workers)
	}
	each := func(adds [][]string) ([]bool, error) { // whether it goes away
		gone := make([]bool, len(adds))
		var g errgroup.Group
		g.SetLimit(s.l.Workers)
		for i, add := range adds {
			g.Go(func() error {
				b, err := with(max(1, s.l.Workers/len(adds)), add)
				gone[i] = err == nil && b.gone()
				return err
			})
		}
		return gone, g.Wait()
	}
	b, err := with(s.l.Workers, nil)
	if err != nil {
		return nil, err
	}
	s.log("  found again: %v, %d schedules %d states %d hops %s", !b.gone(), b.res.Schedules, b.res.States, len(way.hops), time.Since(began))

	// what other parts brought back may do
	s.mu.Lock()
	var others [][]string
	for _, u := range s.v.Parts {
		add := slices.DeleteFunc(slices.Clone(u.Kept), func(k string) bool { return slices.Contains(t.Kept, k) })
		if len(add) > 0 && !slices.ContainsFunc(others, func(o []string) bool { return slices.Equal(o, add) }) {
			others = append(others, add)
		}
	}
	s.mu.Unlock()
	slices.SortStableFunc(others, func(a, b []string) int { return len(a) - len(b) })
	gone, err := each(others)
	if err != nil {
		return nil, err
	}
	if i := slices.Index(gone, true); i >= 0 {
		s.keep(t, others[i])
		return nil, nil
	}

	var add []string
	for b = o; !b.gone(); {
		more := b.asks(slices.Concat(t.Kept, add))
		if len(more) == 0 {
			return b, nil
		}
		gone, err := each(slices.Collect(slices.Chunk(more, 1)))
		if err != nil {
			return nil, err
		}
		var kepts [][]string
		for i, k := range more {
			if gone[i] {
				kepts = append(kepts, append(slices.Clone(t.Kept), k))
			}
		}
		s.log("  goes away with %d of %d alone %s", len(kepts), len(more), time.Since(began))
		if len(kepts) > 0 {
			best, next, err := 0, (*outcome)(nil), error(nil)
			if len(kepts) > 1 {
				if best, next, err = s.try(ctx, t, o, kepts); next == nil {
					return nil, err
				}
			}
			s.keep(t, kepts[best][len(t.Kept):])
			if next != nil && (next.res.Bug != nil || next.res.Complete) {
				return next, nil
			}
			return nil, nil
		}
		add = append(add, more...)
		if b, err = with(s.l.Workers, add); err != nil {
			return nil, err
		}
	}
	but := make([][]string, len(add)) // all but each one
	for i := range add {
		but[i] = slices.Delete(slices.Clone(add), i, i+1)
	}
	gone, err = each(but)
	if err != nil {
		return nil, err
	}
	for i := len(add) - 1; i >= 0; i-- { // those it goes away without are tried without one by one
		if !gone[i] {
			continue
		}
		less := slices.Delete(slices.Clone(add), i, i+1)
		if b, err = with(s.l.Workers, less); err != nil {
			return nil, err
		}
		if b.gone() {
			add = less
		}
	}
	s.keep(t, add)
	return nil, nil
}

func (s *solver) keep(t *Part, add []string) {
	s.mu.Lock()
	defer s.mu.Unlock()
	t.Kept = append(slices.Clone(t.Kept), add...)
}

func (s *solver) log(f string, a ...any) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.l.Log(f, a...)
}

// apart joins the site a bug says isn't apart, if it is one of those.
func (s *solver) apart(o *outcome, bug string) (joined bool, err error) {
	_, a, ok := strings.Cut(bug, "not apart: ")
	if !ok {
		return false, nil
	}
	k, err := strconv.Atoi(strings.TrimSpace(a))
	if err != nil {
		return false, err
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	j := o.model.sites[k]
	if slices.Contains(o.sites, j) {
		return false, fmt.Errorf("go statement at %s joined twice", s.g.at(j))
	}
	s.join(j)
	return true, nil
}

func (s *solver) join(j site) {
	if slices.Contains(s.joined, j) { // another part found out meanwhile
		return
	}
	s.joined = append(s.joined, j)
	s.l.Log("  joined %s", s.g.at(j))
}

// solve checks one part until no bug rests on what is left out of it.
func (s *solver) solve(ctx context.Context, t *Part) (again bool, err error) {
	var next *outcome
	for {
		o := next
		if o == nil {
			if o, err = s.look(ctx, t, t.Kept, s.l.Workers, 0); err != nil {
				return false, err
			}
		}
		if ctx.Err() != nil {
			return false, nil //nolint:nilerr // it isn't needed any more
		}
		r := o.res
		t.limits, t.short, t.exits = limits(r), r.OutOfMemory, slices.Contains(o.model.quits, t.only)
		t.Model, t.had, t.States, t.left, t.joined = o.model, o.kept, r.States, nil, len(o.sites)
		for n, l := range t.Model.sites {
			if r.Satisfied(fmt.Sprintf("Left%d", n)) > 0 {
				t.left = append(t.left, l)
			}
		}
		s.mu.Lock()
		s.v.Rounds++
		n := s.v.Rounds
		s.mu.Unlock()
		s.log("round %d: %d states, %d schedules, %.1fs, %s", n, r.States, r.Schedules, o.took.Seconds(), t.Name)
		if s.l.Round != nil {
			s.l.Round(n, t.Model, o.trace())
		}
		if r.Bug == nil {
			switch {
			case !whole(r):
				t.Kind = Tested
			case len(t.limits) > 0:
				t.Kind, t.maybe = Limited, nil
			default:
				t.Kind, t.maybe = Proven, nil
			}
			t.is(t.Kind, nil)
			t.exits, t.relies = r.Satisfied("Exits") > 0, r.Satisfied("Relies") > 0
			return false, nil
		}
		t.is(t.Kind, r.Bug)
		s.log("%s", strings.Join(t.Trace, "\n"))
		if why := broken(r); why != "" {
			t.Kind, t.Why = CantTell, why
			return false, s.sure(ctx, t)
		}
		if again, err := s.apart(o, r.Bug.Msg); again || err != nil {
			return again, err
		}
		if len(o.rests(o.trace())) > 0 {
			if next, err = s.refine(ctx, t, o); errors.Is(err, errLate) || ctx.Err() != nil {
				t.Kind = Tested
				return false, nil //nolint:nilerr // the time was over
			} else if err != nil {
				return false, err
			}
			s.log("  kept %s", strings.Join(t.Kept, "\n  kept "))
			continue
		}
		if t.ready != nil { // Joins looks at all states, and the others often find a site to join before
			t.ready()
		}
		// it is none if one left out may come between
		all, err := parse(string(o.model.P)) // o may be of a replay
		if err != nil {
			return false, err
		}
		if b := s.check(ctx, all, "Joins", s.l.Workers, 0); b.Bug != nil {
			if again, err := s.apart(o, b.Bug.Msg); again || err != nil {
				return again, err
			}
		}
		t.Kind = Possible
		if strings.Contains(r.Bug.Msg, "can't tell: more than ") {
			t.Kind = Limited
		} else if strings.Contains(r.Bug.Msg, "can't tell: ") {
			t.Kind = CantTell
			if b := s.check(ctx, all, PossibleTest, s.l.Workers, 0); b.Bug != nil && broken(b) == "" {
				t.is(Possible, b.Bug)
			}
		} else if ends := o.relied(); len(ends) > 0 {
			return s.follow(ctx, t, ends)
		}
		return false, s.sure(ctx, t)
	}
}

// follow joins the sites whose goroutines a bug needs to have ended, unless it is sure without.
func (s *solver) follow(ctx context.Context, t *Part, ends []site) (again bool, err error) {
	if err := s.sure(ctx, t); err != nil || t.Kind == Bug {
		return false, err
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	was := t.finding
	t.maybe = &was
	for _, j := range ends {
		s.join(j)
	}
	return true, nil
}

func parse(model string) (*p.Program, error) { return p.Parse(p.Source{Name: "m.p", Text: model}) }
