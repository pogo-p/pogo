package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomMeasures     = flag.Int("random-measures", 4, "programs TestRandomMeasures has verify prove measures of")
	randomMeasuresFrom = flag.Uint64("random-measures-from", 1, "the seed of the first")
)

// A mesProgram is two machines that send each other, and themselves, messages of their two kinds each, count in n, and tell spec H to be cold,
// in between or hot.
type (
	mesProgram struct {
		ms    [2]mesMachine
		start int // of H
	}
	mesMachine struct {
		n      int         // at first
		states [3]mesState // no goto leads to the first, the start state
	}
	mesState struct {
		entry *mesBody
		on    [2]mesRule
	}
	mesRule struct {
		do   p.TransKind
		body mesBody
	}
	mesBody struct {
		ops     []mesOp
		branch  string // "": none
		yes, no []mesOp
	}
	mesOp struct{ do, arg int }
)

const ( // of a mesOp
	mesDown = iota // n = n - 1
	mesSet
	mesSend
	mesTell
	mesGoto // the last
)

const ( // states of H
	mesCold = iota
	mesMid
	mesHot
)

// mesConfig is a state between steps.
type mesConfig struct {
	ms [2]struct {
		state, n int
		entering bool
		inbox    string // the kinds on their way, the first first
	}
	spec int
}

// mesLabel is what a step takes: a message of kind, or with -1 the goto that machine at comes from.
type mesLabel struct{ at, kind int }

type mesStep struct {
	from, to       mesConfig
	took           mesLabel
	cooled, heated bool // on the way
	round          bool // an entry's goto, to a state that entries alone lead back from
}

func newMesProgram(seed uint64) *mesProgram {
	r := rand.New(rand.NewPCG(seed, 21)) //nolint:gosec // a test's
	ops := func(most int, last bool) (out []mesOp) {
		for range r.IntN(most + 1) {
			switch k := r.IntN(8); {
			case k < 2:
				out = append(out, mesOp{mesDown, 0})
			case k < 3:
				out = append(out, mesOp{mesSet, r.IntN(3)})
			case k < 6:
				out = append(out, mesOp{mesSend, r.IntN(4)})
			default:
				out = append(out, mesOp{mesTell, r.IntN(3)})
			}
		}
		if last && r.IntN(4) == 0 {
			out = append(out, mesOp{mesGoto, 1 + r.IntN(2)})
		}
		return out
	}
	body := func() (b mesBody) {
		if b.ops = ops(2, true); len(b.ops) > 0 && b.ops[len(b.ops)-1].do == mesGoto || r.IntN(2) == 0 {
			return b
		}
		b.branch = []string{"$", "n > 0"}[r.IntN(2)]
		b.yes, b.no = ops(2, true), ops(2, true)
		return b
	}
	prog := &mesProgram{start: r.IntN(3)}
	for m := range prog.ms {
		prog.ms[m].n = r.IntN(3)
		for s := range prog.ms[m].states {
			st := &prog.ms[m].states[s]
			if s == 0 || r.IntN(2) == 0 {
				b := body()
				st.entry = &b
			}
			for k := range st.on {
				switch r.IntN(6) {
				case 0:
					st.on[k].do = p.Ignore
				case 1:
					st.on[k].do = p.Defer
				default:
					st.on[k] = mesRule{p.Do, body()}
				}
			}
		}
	}
	return prog
}

// steps are those from c: with P's inboxes, or inOrder false, which take any message next. ok is false where a kind is on its way twice, or n
// leaves -1 to 3.
func (prog *mesProgram) steps(c mesConfig, inOrder bool) (out []mesStep, ok bool) {
	ok = true
	for at := range c.ms {
		m := &c.ms[at]
		st := &prog.ms[at].states[m.state]
		if m.entering {
			to := c
			to.ms[at].entering = false
			out = append(out, prog.run(mesStep{from: c, to: to, took: mesLabel{at, -1}}, st.entry, &ok)...)
			continue
		}
		for i, k := range m.inbox {
			rule := &st.on[int(k-'0')%2]
			if rule.do == p.Defer {
				continue
			}
			to := c
			to.ms[at].inbox = m.inbox[:i] + m.inbox[i+1:]
			step := mesStep{from: c, to: to, took: mesLabel{at, int(k - '0')}}
			if rule.do == p.Ignore {
				out = append(out, step)
			} else {
				out = append(out, prog.run(step, &rule.body, &ok)...)
			}
			if inOrder {
				break
			}
		}
	}
	return out, ok
}

// run is how b may end step, begun.
func (prog *mesProgram) run(step mesStep, b *mesBody, ok *bool) []mesStep {
	if b == nil {
		return []mesStep{step}
	}
	sent := false // to the other machine
	do := func(s mesStep, ops []mesOp) mesStep {
		m := &s.to.ms[s.took.at]
		for _, o := range ops {
			switch o.do {
			case mesDown:
				m.n--
			case mesSet:
				m.n = o.arg
			case mesSend:
				sent = sent || o.arg/2 != s.took.at
				to, kind := &s.to.ms[o.arg/2].inbox, fmt.Sprint(o.arg)
				*ok = *ok && !strings.Contains(*to, kind)
				*to += kind
			case mesTell:
				*ok = *ok && !sent // verify wants it said before
				s.to.spec = o.arg
				s.cooled, s.heated = s.cooled || o.arg == mesCold, s.heated || o.arg == mesHot
			case mesGoto:
				s.round = s.took.kind < 0 && prog.ms[s.took.at].round(m.state, o.arg)
				m.state, m.entering = o.arg, true
			}
		}
		*ok = *ok && m.n >= -1 && m.n <= 3
		return s
	}
	step = do(step, b.ops)
	switch n := step.to.ms[step.took.at].n; {
	case b.branch == "":
		return []mesStep{step}
	case b.branch == "$":
		return []mesStep{do(step, b.yes), do(step, b.no)}
	case n > 0:
		return []mesStep{do(step, b.yes)}
	default:
		return []mesStep{do(step, b.no)}
	}
}

// round says that entries' gotos alone may lead from state t to s.
func (m *mesMachine) round(s, t int) bool {
	goes := func(s, t int) bool {
		b := m.states[s].entry
		return b != nil && slices.ContainsFunc(slices.Concat(b.ops, b.yes, b.no), func(o mesOp) bool { return o == mesOp{mesGoto, t} })
	}
	return goes(t, s) || goes(t, 3-t) && goes(3-t, s)
}

// graph is every state from the first and the steps between; ok is false past limit states, or where steps says so.
func (prog *mesProgram) graph(inOrder bool, limit int) (states []mesConfig, steps []mesStep, ok bool) {
	first := mesConfig{spec: prog.start}
	for m := range first.ms {
		first.ms[m].n, first.ms[m].entering = prog.ms[m].n, true
	}
	seen := map[mesConfig]bool{first: true}
	states = []mesConfig{first}
	for i := 0; i < len(states); i++ {
		next, ok := prog.steps(states[i], inOrder)
		if !ok || len(states) > limit {
			return nil, nil, false
		}
		for _, s := range next {
			if !inOrder { // what is on its way is a set
				for m := range s.to.ms {
					in := []byte(s.to.ms[m].inbox)
					slices.Sort(in)
					s.to.ms[m].inbox = string(in)
				}
			}
			if steps = append(steps, s); !seen[s.to] {
				seen[s.to] = true
				states = append(states, s.to)
			}
		}
	}
	return states, steps, true
}

// staysHot says that a run of prog, with P's inboxes, ends in H's hot state, or goes on for ever, fair to both machines, through hot states and
// none that is cold.
func (prog *mesProgram) staysHot() (bad, ok bool) {
	states, steps, ok := prog.graph(true, 3000)
	if !ok {
		return false, false
	}
	next, back := map[mesConfig][]mesStep{}, map[mesConfig][]mesStep{}
	can := map[mesConfig][2]bool{}
	for _, s := range steps {
		c := can[s.from]
		c[s.took.at] = true
		can[s.from] = c
		if !s.cooled {
			next[s.from], back[s.to] = append(next[s.from], s), append(back[s.to], s)
		}
	}
	spread := func(from mesConfig, over map[mesConfig][]mesStep, end func(mesStep) mesConfig) map[mesConfig]bool {
		in, todo := map[mesConfig]bool{from: true}, []mesConfig{from}
		for len(todo) > 0 {
			c := todo[0]
			todo = todo[1:]
			for _, s := range over[c] {
				if t := end(s); !in[t] {
					in[t] = true
					todo = append(todo, t)
				}
			}
		}
		return in
	}
	done := map[mesConfig]bool{}
	for _, c := range states {
		if can[c] == [2]bool{} && c.spec == mesHot {
			return true, true
		}
		if done[c] {
			continue
		}
		there := spread(c, next, func(s mesStep) mesConfig { return s.to })
		from := spread(c, back, func(s mesStep) mesConfig { return s.from })
		hot, goes, fair := false, false, [2]bool{}
		for d := range there {
			if !from[d] {
				continue
			}
			done[d] = true
			hot = hot || d.spec == mesHot
			for m := range fair {
				fair[m] = fair[m] || !can[d][m]
			}
			for _, s := range next[d] {
				if there[s.to] && from[s.to] {
					goes, hot, fair[s.took.at] = true, hot || s.heated, true
				}
			}
		}
		if goes && hot && fair == [2]bool{true, true} {
			return true, true
		}
	}
	return false, true
}

// mesNumber is a number of a measure, as written and in a state.
type mesNumber struct {
	text string
	of   func(c *mesConfig) int
	bool bool
}

func mesNumbers() (out []mesNumber) {
	is := func(text string, holds func(c *mesConfig) bool) {
		value := func(want bool) func(*mesConfig) int {
			return func(c *mesConfig) int {
				if holds(c) == want {
					return 1
				}
				return 0
			}
		}
		out = append(out, mesNumber{text, value(true), true}, mesNumber{"!" + text, value(false), true})
	}
	for m, name := range []string{"a()", "b()"} {
		n := mesNumber{name + ".n", func(c *mesConfig) int { return c.ms[m].n }, false}
		out = append(out, n, n, n, n)
		is(fmt.Sprintf("enters%d()", m), func(c *mesConfig) bool { return c.ms[m].entering })
		is("started "+name, func(c *mesConfig) bool { return c.ms[m].state > 0 || !c.ms[m].entering })
		is("("+name+" is S1)", func(c *mesConfig) bool { return c.ms[m].state == 1 })
	}
	for k := range 4 {
		is(fmt.Sprintf("flies%d()", k), func(c *mesConfig) bool { return strings.Contains(c.ms[k/2].inbox, fmt.Sprint(k)) })
	}
	is("(H is Hot)", func(c *mesConfig) bool { return c.spec == mesHot })
	return out
}

type mesMeasure struct {
	nums  []mesNumber
	picks [5]bool // kinds, and gotos last
}

func (ms *mesMeasure) source(name string) string {
	var nums, by []string
	for _, n := range ms.nums {
		nums = append(nums, n.text)
	}
	if ms.picks == [5]bool{true, true, true, true, true} {
		return fmt.Sprintf("measure %s for H: (%s);\n", name, strings.Join(nums, ", "))
	}
	for k, picked := range ms.picks[:4] {
		switch {
		case picked && !ms.picks[4]:
			by = append(by, fmt.Sprintf("e is e%d", k))
		case !picked && ms.picks[4]:
			by = append(by, fmt.Sprintf("!(e is e%d)", k))
		}
	}
	op := " || "
	if ms.picks[4] {
		op = " && "
	}
	return fmt.Sprintf("measure %s for H: (%s) by (e: event) :: %s;\n", name, strings.Join(nums, ", "), strings.Join(by, op))
}

// The parts of the rule.
const (
	mesHelped = iota // in a hot state a message that fits can be taken
	mesFloor         // no number is below 0
	mesLower         // the first number that changes goes down
	mesTaken         // taking a message that fits lowers a number
	mesStays         // one that fits can still be taken
	mesRound         // entries whose gotos go round lower a number
	mesPassed        // a step through a hot state lowers a number, or leaves a message that fits
	mesParts
)

// breaks is which parts of the rule ms breaks in those states and steps.
func (prog *mesProgram) breaks(ms *mesMeasure, states []mesConfig, steps []mesStep) (out [mesParts]bool) {
	helps := func(c *mesConfig) (ls []mesLabel) {
		for at, m := range c.ms {
			if m.entering && ms.picks[4] {
				ls = append(ls, mesLabel{at, -1})
			}
			for _, k := range m.inbox {
				if kind := int(k - '0'); ms.picks[kind] && prog.ms[at].states[m.state].on[kind%2].do != p.Defer {
					ls = append(ls, mesLabel{at, kind})
				}
			}
		}
		return ls
	}
	for _, c := range states {
		if c.spec == mesHot && helps(&c) == nil {
			out[mesHelped] = true
		}
		for _, n := range ms.nums {
			if c.spec != mesCold && !n.bool && n.of(&c) < 0 {
				out[mesFloor] = true
			}
		}
	}
	for _, s := range steps {
		if s.from.spec == mesCold || s.to.spec == mesCold || s.cooled {
			continue
		}
		change := 0
		for _, n := range ms.nums {
			if change = n.of(&s.to) - n.of(&s.from); change != 0 {
				break
			}
		}
		if change != 0 {
			out[mesLower] = out[mesLower] || change > 0
			continue
		}
		after := helps(&s.to)
		for _, l := range helps(&s.from) {
			if l == s.took {
				out[mesTaken] = true
			} else if !slices.Contains(after, l) {
				out[mesStays] = true
			}
		}
		out[mesRound] = out[mesRound] || s.round
		out[mesPassed] = out[mesPassed] || s.heated && s.to.spec != mesHot && after == nil
	}
	return out
}

// source is prog in P, with a rule that lists states, its every one.
func (prog *mesProgram) source(states []mesConfig, mss []*mesMeasure) string {
	var b strings.Builder
	b.WriteString("event e0; event e1; event e2; event e3; event tCold; event tMid; event tHot;\n")
	write := func(ops []mesOp) {
		for _, o := range ops {
			switch o.do {
			case mesDown:
				b.WriteString(" n = n - 1;")
			case mesSet:
				fmt.Fprintf(&b, " n = %d;", o.arg)
			case mesSend:
				fmt.Fprintf(&b, " send %s(), e%d;", []string{"a", "b"}[o.arg/2], o.arg)
			case mesTell:
				fmt.Fprintf(&b, " announce %s;", []string{"tCold", "tMid", "tHot"}[o.arg])
			case mesGoto:
				fmt.Fprintf(&b, " goto S%d;", o.arg)
			}
		}
	}
	body := func(x *mesBody) {
		b.WriteString(" {")
		if write(x.ops); x.branch != "" {
			fmt.Fprintf(&b, " if (%s) {", x.branch)
			write(x.yes)
			b.WriteString(" } else {")
			write(x.no)
			b.WriteString(" }")
		}
		b.WriteString(" }\n")
	}
	for m, name := range []string{"A", "B"} {
		low := strings.ToLower(name)
		fmt.Fprintf(&b, "pure %s(): %s;\naxiom %[1]s() != default(%[2]s);\naxiom forall (m: %[2]s) :: m == %[1]s();\ninit-condition %[1]s().n == %[3]d;\nmachine %[2]s {\n  var n: int;\n",
			low, name, prog.ms[m].n)
		for s, st := range prog.ms[m].states {
			fmt.Fprintf(&b, "  %sstate S%d {\n", []string{"start ", "", ""}[s], s)
			if st.entry != nil {
				b.WriteString("    entry")
				body(st.entry)
			}
			for k, rule := range st.on {
				switch ev := 2*m + k; rule.do {
				case p.Ignore:
					fmt.Fprintf(&b, "    ignore e%d;\n", ev)
				case p.Defer:
					fmt.Fprintf(&b, "    defer e%d;\n", ev)
				default:
					fmt.Fprintf(&b, "    on e%d do", ev)
					body(&rule.body)
				}
			}
			b.WriteString("  }\n")
		}
		b.WriteString("}\n")
	}
	b.WriteString("spec H observes tCold, tMid, tHot {\n")
	for s, name := range []string{"cold state Cold", "state Mid", "hot state Hot"} {
		if s == prog.start {
			b.WriteString("start ")
		}
		b.WriteString(name + " { on tCold goto Cold; on tMid goto Mid; on tHot goto Hot; }\n")
	}
	b.WriteString("}\n")
	for k := range 4 {
		fmt.Fprintf(&b, "pure flies%d(): bool = exists (e: e%[1]d) :: inflight e;\ninvariant one%[1]d: forall (e: e%[1]d, f: e%[1]d) :: inflight e && inflight f ==> e == f;\n", k)
	}
	for m, name := range []string{"a", "b"} {
		fmt.Fprintf(&b, "pure enters%d(): bool = exists (e: event) :: inflight e && e targets %s() && enters(e);\n", m, name)
	}
	b.WriteString(`pure enters(e: event): bool = !(e is e0) && !(e is e1) && !(e is e2) && !(e is e3);
invariant once: forall (e: event, f: event, m: machine) :: inflight e && inflight f && e targets m && f targets m && enters(e) && enters(f) ==> e == f;
invariant told: forall (e: event) :: inflight e ==> !(e is tCold) && !(e is tMid) && !(e is tHot);
invariant targeted: forall (e: event) :: inflight e ==> (e is e0 || e is e1 ==> e targets a()) && (e is e2 || e is e3 ==> e targets b());
invariant reached: `)
	for i, c := range states {
		if i > 0 {
			b.WriteString("\n  || ")
		}
		fmt.Fprintf(&b, "H is %s", []string{"Cold", "Mid", "Hot"}[c.spec])
		not := func(holds bool) string {
			if holds {
				return ""
			}
			return "!"
		}
		for m, name := range []string{"a()", "b()"} {
			at := c.ms[m]
			fmt.Fprintf(&b, " && %sstarted %s && %[2]s is S%d && %[2]s.n == %[4]d && %senters%d()", not(at.state > 0 || !at.entering), name, at.state, at.n, not(at.entering), m)
			for k := 2 * m; k < 2*m+2; k++ {
				fmt.Fprintf(&b, " && %sflies%d()", not(strings.Contains(at.inbox, fmt.Sprint(k))), k)
			}
		}
	}
	b.WriteString(";\n")
	for i, ms := range mss {
		fmt.Fprintf(&b, "%sProof { prove m%d using *; }\n", ms.source(fmt.Sprintf("m%d", i)), i) // the rules hold by how they are made
	}
	return b.String()
}

// mesTry is the program of seed with measures for it, where those are of use: it has a hot state, and not too many others.
func mesTry(seed uint64, measures int) (prog *mesProgram, states []mesConfig, steps []mesStep, mss []*mesMeasure) {
	prog = newMesProgram(seed)
	states, steps, ok := prog.graph(false, 40)
	if !ok || len(states) < 4 || !slices.ContainsFunc(steps, func(s mesStep) bool { return s.heated || s.from.spec == mesHot }) {
		return nil, nil, nil, nil
	}
	r := rand.New(rand.NewPCG(seed, 22)) //nolint:gosec // a test's
	pool := mesNumbers()
	for range measures {
		ms := &mesMeasure{}
		for range 1 + r.IntN(4) {
			ms.nums = append(ms.nums, pool[r.IntN(len(pool))])
		}
		for ms.picks == [5]bool{} {
			all := r.IntN(3) == 0
			for k := range ms.picks {
				ms.picks[k] = all || r.IntN(2) == 0
			}
		}
		mss = append(mss, ms)
	}
	return prog, states, steps, mss
}

// TestMeasureRule: where a measure keeps the rule, no run stays hot; and without any one part of the rule, some does.
func TestMeasureRule(t *testing.T) {
	t.Parallel()
	programs, kept := 0, 0
	var without [mesParts]int
	for seed := *randomMeasuresFrom; seed < *randomMeasuresFrom+60000; seed++ {
		prog, states, steps, mss := mesTry(seed, 60)
		if prog == nil {
			continue
		}
		bad, ok := prog.staysHot()
		if !ok {
			continue
		}
		programs++
		for _, ms := range mss {
			broken, last := 0, 0
			for part, is := range prog.breaks(ms, states, steps) {
				if is {
					broken, last = broken+1, part
				}
			}
			switch {
			case broken == 0 && bad:
				t.Fatalf("seed %d: a run stays hot for all that the measure says\n%s", seed, prog.source(states, []*mesMeasure{ms}))
			case broken == 0:
				kept++
			case broken == 1 && bad:
				without[last]++
			}
		}
	}
	t.Logf("%d programs, %d measures that keep the rule; runs that stay hot for all but one part of it: %v", programs, kept, without)
	if kept < 100 {
		t.Errorf("only %d measures keep the rule", kept)
	}

	// Each time H is hot, a's S2 takes e1, but its entry leaves for S1 first, which defers it.
	lost := &mesProgram{start: mesMid}
	lost.ms[0].states = [3]mesState{
		{entry: &mesBody{ops: []mesOp{{mesGoto, 1}}}, on: [2]mesRule{1: {do: p.Defer}}},
		{on: [2]mesRule{{p.Do, mesBody{ops: []mesOp{{mesTell, mesHot}, {mesSend, 0}, {mesGoto, 2}}}}, {do: p.Defer}}},
		{entry: &mesBody{ops: []mesOp{{mesTell, mesMid}, {mesGoto, 1}}}},
	}
	lost.ms[1].states[0].entry = &mesBody{ops: []mesOp{{mesSend, 1}, {mesSend, 0}}}
	states, steps, _ := lost.graph(false, 40)
	broken := lost.breaks(&mesMeasure{picks: [5]bool{1: true}}, states, steps)
	if bad, ok := lost.staysHot(); bad && ok && broken == [mesParts]bool{mesStays: true} {
		without[mesStays]++
	}
	for part, n := range without {
		if n == 0 && part != mesFloor { // finite programs have no number that goes down for ever
			t.Errorf("no run stays hot without part %d of the rule: is it needed?", part)
		}
	}
}

// TestRandomMeasures: verify proves just those measures that keep the rule in every state and step there is, which it is told.
func TestRandomMeasures(t *testing.T) {
	t.Parallel()
	for seed, left := *randomMeasuresFrom, *randomMeasures; left > 0; seed++ {
		prog, states, steps, all := mesTry(seed, 300)
		if prog == nil {
			continue
		}
		var mss []*mesMeasure
		var want [][mesParts]bool
		keeps, parts := 0, map[[mesParts]bool]bool{}
		for _, ms := range all { // some that keep it, and one for each way not to
			switch broken := prog.breaks(ms, states, steps); {
			case broken == [mesParts]bool{}:
				if keeps++; keeps > 3 {
					continue
				}
			case parts[broken] || len(parts) > 2:
				continue
			default:
				parts[broken] = true
			}
			mss, want = append(mss, ms), append(want, prog.breaks(ms, states, steps))
		}
		if keeps == 0 {
			continue
		}
		left--
		src := prog.source(states, mss)
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			res, err := program(t, src).Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategyProof, Workers: 4, Timeout: 3 * time.Second, Unroll: 4})
			if err != nil {
				t.Fatalf("%v\n%s", err, src)
			}
			for i, r := range res.Results {
				if missing := r.Failures(); (len(missing) == 0) != (want[i] == [mesParts]bool{}) {
					t.Errorf("%s: the parts of the rule it breaks: %v; not proved: %+v\n%s", r.Name, want[i], missing, src)
				}
			}
		})
	}
}
