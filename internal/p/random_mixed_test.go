package p_test

import (
	"flag"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/pogo-p/pogo/internal/p"
)

var (
	randomMixed     = flag.Int("random-mixed", 8, "programs TestRandomMixed makes")
	randomMixedFrom = flag.Uint64("random-mixed-from", 1, "the seed of the first")
)

// mixedPrograms, under testdata/pogo, each mix much of what verify knows. A test runs all but turns.p, whose rules the search can follow.
var mixedPrograms = []string{
	"mixed/asks.p", "mixed/defers.p", "mixed/guests.p", "mixed/ids.p", "mixed/jobs.p", "mixed/lock.p", "mixed/news.p", "mixed/order.p",
	"mixed/pays.p", "mixed/probes.p", "mixed/ticks.p", "mixed/turns.p",
}

// provedPrograms are others that verify proves and the explicit search or check can run.
var provedPrograms = []string{
	"reductions/before.p", "reductions/coins.p", "reductions/unread.p", "differences/measure.p", "differences/visited.p", "differences/waiting.p",
	"tla/CRDT.p", "tla/ReplicatedLog.p", "tla/TwoPhase.p", "verify/5_Consensus/PSrc/System.p",
	"verify/6_DistributedLock/PSrc/System.p", "verify/7_ShardedKV/PSrc/System.p",
}

// A mixed is a program with its proof apart: its machines and specs as lines, a statement each, and its rules in no lemmas.
type mixed struct {
	code     []string
	decls    string // types, events, pure functions, what the proof takes as true, and tests
	rules    []mixedRule
	measures []mixedRule
}

type mixedRule struct{ name, decl string }

// declarations are the top-level ones of text, or those in a lemma, without comments.
func declarations(text string) (out []string) {
	var b strings.Builder
	depth, quoted := 0, false
	for line := range strings.Lines(text) {
		for i := 0; i < len(line); i++ {
			c := line[i]
			if c == '"' {
				quoted = !quoted
			}
			if !quoted && strings.HasPrefix(line[i:], "//") {
				b.WriteByte('\n')
				break
			}
			b.WriteByte(c)
			if quoted {
				continue
			}
			switch c {
			case '{', '(', '[':
				depth++
			case '}', ')', ']':
				depth--
			}
			kind, _, _ := strings.Cut(strings.TrimSpace(b.String()), " ")
			block := slices.Contains([]string{"machine", "spec", "fun", "enum", "Lemma", "Theorem", "Proof"}, kind)
			if depth == 0 && (c == ';' || c == '}' && block) {
				out = append(out, strings.TrimSpace(b.String())+"\n")
				b.Reset()
			}
		}
	}
	return out
}

func readMixed(t *testing.T, file string) *mixed {
	t.Helper()
	text, err := os.ReadFile(filepath.Join(testdataRoot, "pogo", file)) //nolint:gosec // one of this file's lists
	if err != nil {
		t.Fatal(err)
	}
	m := &mixed{}
	var read func(text string)
	read = func(text string) {
		for _, decl := range declarations(text) {
			kind, rest, _ := strings.Cut(decl, " ")
			name := mixedName.FindString(rest)
			switch kind {
			case "machine", "spec", "fun":
				m.code = append(m.code, strings.Split(decl, "\n")...)
			case "Lemma", "Theorem":
				_, body, _ := strings.Cut(decl, "{")
				read(body[:strings.LastIndex(body, "}")])
			case "Proof":
			case "invariant":
				m.rules = append(m.rules, mixedRule{name, decl})
			case "measure":
				m.measures = append(m.measures, mixedRule{name, decl})
			default:
				m.decls += decl
			}
		}
	}
	read(string(text))
	if len(m.code) == 0 || len(m.rules)+len(m.measures) == 0 {
		t.Fatalf("%s: %d lines and %d rules", file, len(m.code), len(m.rules))
	}
	return m
}

var (
	mixedName    = regexp.MustCompile(`\w+`)
	mixedSimple  = regexp.MustCompile(`^\s+(\w+(\.\w+|\[.*\])? (=|\+=|-=) .*|send .*|announce .*|goto .*|raise .*|assert .*|assume .*);$`)
	mixedHandler = regexp.MustCompile(`^\s+on (\w+) do .*\}$`) // one on a line
	mixedField   = regexp.MustCompile(`\w+\(\)(\.\w+)+`)       // as in boss().w.left
	mixedPasses  = regexp.MustCompile(`^\s*(ignore|defer) `)
	mixedNumber  = regexp.MustCompile(`\b\d+\b`)
	mixedState   = regexp.MustCompile(`\bstate (\w+)`)
	mixedEvent   = regexp.MustCompile(`\bevent (\w+)`)
	mixedInt     = regexp.MustCompile(`\bvar (\w+): int\b`)
)

// change makes one small mistake in m, or none where the place it picks has nothing of the kind.
func (m *mixed) change(g picker) {
	code := m.code
	all := m.decls + strings.Join(code, "\n")
	name := func(re *regexp.Regexp) string {
		if found := re.FindAllStringSubmatch(all, -1); found != nil {
			return found[g.IntN(len(found))][1]
		}
		return "none"
	}
	at := func(ok func(line string) bool) *string {
		var out []int
		for i, line := range code {
			if ok(line) {
				out = append(out, i)
			}
		}
		if out == nil {
			return new(string)
		}
		return &code[out[g.IntN(len(out))]]
	}
	swap := func(a, b string) {
		line := at(func(line string) bool { return strings.Contains(line, a) || strings.Contains(line, b) })
		if strings.Contains(*line, a) {
			a, b = b, a
		}
		*line = strings.Replace(*line, b, a, 1)
	}
	line := at(mixedSimple.MatchString)
	switch g.IntN(24) {
	case 0, 1:
		*line = ""
	case 2:
		*line += "\n" + *line
	case 3, 4:
		other := at(mixedSimple.MatchString)
		*line, *other = *other, *line
	case 5:
		swap("defer ", "ignore ")
	case 22:
		swap(" - ", " + ")
	case 23:
		line = at(mixedHandler.MatchString)
		*line = mixedHandler.ReplaceAllString(*line, g.one("", "ignore $1;", "defer $1;"))
	case 6:
		line = at(mixedNumber.MatchString)
		*line = mixedNumber.ReplaceAllStringFunc(*line, func(n string) string {
			k, _ := strconv.Atoi(n)
			return strconv.Itoa(max(0, k+1-2*g.IntN(2)))
		})
	case 7:
		swap(" == ", g.one(" != ", " >= ", " <= "))
	case 8:
		swap(name(mixedEvent), name(mixedEvent))
	case 9:
		swap("goto "+name(mixedState), "goto "+name(mixedState))
	case 10, 11, 20, 21:
		k, ev := name(mixedInt), name(mixedEvent)
		*line += "\n" + g.one("raise halt;", "return;", "if ($) { return; }", "if ($) { raise halt; }", "while ($) { }", "send this, "+ev+";",
			"goto "+name(mixedState)+";", "announce "+ev+";", "raise "+ev+";", "receive { case "+ev+": { } }",
			"while ("+k+" > 0) { "+k+" = "+k+" - 1; }", "while ("+k+" == 1) { }")
	case 12:
		line = at(func(line string) bool { return strings.Contains(line, "if (") && strings.HasSuffix(line, "{") })
		if before, _, ok := strings.Cut(*line, "if ("); ok {
			*line = before + "if ($) {"
		}
	case 13:
		swap(g.one(" hot ", " cold "), " ")
	case 14, 15, 16, 17: // a state says less, or nothing, of some event
		line = at(mixedPasses.MatchString)
		if first, rest, ok := strings.Cut(*line, ", "); ok && g.IntN(2) == 0 {
			*line = mixedPasses.FindString(first) + rest
		} else {
			*line = ""
		}
	case 18:
		if len(m.rules) > 0 {
			r := &m.rules[g.IntN(len(m.rules))]
			r.decl = strings.Replace(r.decl, g.one(" && ", " ==> "), " || ", 1)
		}
	case 19:
		if len(m.measures) == 0 {
			return
		}
		r := &m.measures[g.IntN(len(m.measures))]
		nums, by, _ := strings.Cut(r.decl, " by ")
		switch g.IntN(4) {
		case 0:
			r.decl = strings.TrimSuffix(nums, ";\n") + ";\n"
		case 1:
			r.decl = nums + " by (e: event) :: e is " + name(mixedEvent) + ";\n"
		case 2: // with a number that goes the other way
			r.decl = mixedField.ReplaceAllString(nums, "(9 - $0)") + " by " + by
		default: // without its first number
			head, rest, _ := strings.Cut(nums, "(")
			if _, rest, ok := strings.Cut(rest, ", "); ok {
				r.decl = head + "(" + rest + " by " + by
			}
		}
	}
}

// source is m's program with the rules kept: a proof of them, then one of each measure and that no step fails.
func (m *mixed) source(kept []mixedRule) string {
	var b strings.Builder
	b.WriteString(m.decls + strings.Join(m.code, "\n") + "\n")
	var names []string
	for _, r := range kept {
		names = append(names, r.name)
		b.WriteString(r.decl)
	}
	using, all := "", strings.Join(names, ", ")
	if names != nil {
		using = " using " + all
		fmt.Fprintf(&b, "Proof Rules { prove %s; }\n", all)
	}
	var prove strings.Builder
	for _, r := range m.measures {
		b.WriteString(r.decl)
		fmt.Fprintf(&prove, " prove %s%s;", r.name, using)
	}
	fmt.Fprintf(&b, "Proof Rest {%s prove default%s; }\n", &prove, using)
	return b.String()
}

// A mixedBug is what a run of a program shows: a rule or a measure that it breaks, a spec that stays hot, a machine that waits for ever, or
// else a step that fails.
type mixedBug struct {
	rule, measure string
	hot, waits    bool
	says          string
}

func (b mixedBug) kind() string {
	switch {
	case b.rule != "":
		return "breaks a rule"
	case b.measure != "" || b.hot:
		return "stays hot"
	case b.waits:
		return "waits for ever"
	}
	return "fails"
}

// bugs are those that check, or the explicit search of verify, finds in m.
func (m *mixed) bugs(t *testing.T) (out []mixedBug) {
	t.Helper()
	const hangs = "infinite loop"
	src := m.source(m.rules)
	prog := program(t, src)
	for _, test := range prog.Tests {
		r := prog.Check(t.Context(), test, p.Options{Exhaustive: true, Workers: 2, MaxSteps: 2000, Timeout: 5 * time.Second})
		if r.Bug == nil {
			continue
		}
		msg := r.Bug.Msg
		if r.Bug.Internal {
			t.Errorf("%s\n%s", msg, src)
		}
		out = append(out, mixedBug{hot: strings.Contains(msg, "liveness: ") || strings.Contains(msg, hangs), waits: strings.Contains(msg, "deadlock: "),
			says: "check says " + msg})
	}
	res, err := prog.Verify(t.Context(), p.VerifyOptions{Strategy: p.StrategySearch, Workers: 2, Timeout: time.Second, Unroll: 3, Machines: 3, Messages: 1,
		SearchTimeout: 2 * time.Second, Explore: 5000, ExploreTimeout: 5 * time.Second, Initial: 100})
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	for _, c := range res.Counterexamples {
		if !c.Explicit || !c.Broken && c.Hot == "" {
			continue
		}
		b := mixedBug{hot: c.Hot != "" || strings.Contains(c.What, hangs),
			says: fmt.Sprintf("the search breaks %s %s after %s", c.What, c.At, c.After())}
		if rule, ok := strings.CutPrefix(c.What, "invariant "); ok {
			b.rule = rule
		} else if what, ok := strings.CutPrefix(c.What, "measure "); ok {
			b.measure, _, _ = strings.Cut(what, ":")
		}
		out = append(out, b)
	}
	return out
}

// A mixedProof is what verify proves of a program: these rules and measures, and if safe that no step fails.
type mixedProof struct {
	rules, measures []string
	safe            bool
	src             string
}

// proves has verify prove what it can of m, without the rules that it can't.
func (m *mixed) proves(t *testing.T, timeout time.Duration) (out mixedProof) {
	t.Helper()
	prove := func(block string) []p.ProofResult {
		res, err := program(t, out.src).Verify(t.Context(),
			p.VerifyOptions{Strategy: p.StrategyProof, Workers: 2, Timeout: timeout, Unroll: 3, Proofs: []string{block}})
		if err != nil {
			t.Fatalf("%v\n%s", err, out.src)
		}
		return res.Results
	}
	rests := func(o p.Obligation) bool { // what is proved rests on these, where past a failing assert there is no run
		return strings.HasPrefix(o.What, "loop invariant") || strings.HasPrefix(o.What, "a spec observes ")
	}
	kept := slices.Clone(m.rules)
	for before := -1; before != len(kept) && len(kept) > 0; {
		before = len(kept)
		out.src = m.source(kept)
		res := prove("Rules")[0]
		if out.rules = res.Proved; slices.ContainsFunc(res.Failures(), rests) {
			out.rules = nil
		}
		kept = slices.DeleteFunc(kept, func(r mixedRule) bool { return !slices.Contains(out.rules, r.name) })
	}
	out.src = m.source(kept)
	res := prove("Rest")
	for i, r := range m.measures {
		if len(res[i].Failures()) == 0 {
			out.measures = append(out.measures, r.name)
		}
	}
	out.safe = len(res[len(m.measures)].Failures()) == 0
	return out
}

// rulesOut says that no run of m shows b, if the proof is right. None is about a machine that waits, and only a measure says that handlers end.
func (pr mixedProof) rulesOut(m *mixed, b mixedBug) bool {
	switch {
	case b.rule != "":
		return slices.Contains(pr.rules, b.rule)
	case b.measure != "":
		return slices.Contains(pr.measures, b.measure)
	case b.hot:
		return len(pr.measures) > 0 && len(pr.measures) == len(m.measures)
	}
	return pr.safe && !b.waits
}

// TestMixed: verify proves all of the programs of testdata/pogo/mixed, and no run breaks them.
func TestMixed(t *testing.T) {
	t.Parallel()
	for _, file := range mixedPrograms {
		t.Run(file, func(t *testing.T) {
			t.Parallel()
			m := readMixed(t, file)
			if bugs := m.bugs(t); bugs != nil {
				t.Errorf("%+v", bugs)
			}
			if got := m.proves(t, 10*time.Second); !got.safe || len(got.rules) < len(m.rules) || len(got.measures) < len(m.measures) {
				t.Errorf("only %v, %v, safe %v", got.rules, got.measures, got.safe)
			}
		})
	}
}

// TestRandomMixed: of a program that verify proves, with up to three small mistakes, it proves nothing that a run breaks.
func TestRandomMixed(t *testing.T) {
	t.Parallel()
	var mu sync.Mutex
	var buggy, rules, kept, safe, measures int
	kinds := map[string]int{}
	t.Cleanup(func() {
		t.Logf("%d of %d programs have a bug: %v; of them, %d of %d rules and %d measures proved, %d programs safe", buggy, *randomMixed, kinds, kept, rules,
			measures, safe)
	})
	for i := range *randomMixed {
		seed := *randomMixedFrom + uint64(i) //nolint:gosec // a count
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			g := picker{rand.New(rand.NewPCG(seed, 31))} //nolint:gosec // a test's programs
			file := g.one(mixedPrograms...)
			if g.IntN(3) == 0 {
				file = g.one(provedPrograms...)
			}
			m := changed(t, g, file)
			bugs := m.bugs(t)
			if bugs == nil {
				return // no proof of it is wrong
			}
			t.Logf("%s: %s", file, bugs[0].says)
			proof := m.proves(t, 500*time.Millisecond)
			for _, b := range bugs {
				if proof.rulesOut(m, b) {
					t.Errorf("seed %d, of %s: proved, but %s\n%s", seed, file, b.says, proof.src)
				}
			}
			mu.Lock()
			defer mu.Unlock()
			buggy, rules, kept, measures = buggy+1, rules+len(m.rules), kept+len(proof.rules), measures+len(proof.measures)
			if proof.safe {
				safe++
			}
			for _, b := range bugs {
				kinds[b.kind()]++
			}
		})
	}
}

// changed is file's program with one to three small mistakes, still P.
func changed(t *testing.T, g picker, file string) *mixed {
	t.Helper()
	was := readMixed(t, file)
	for range 200 {
		m := readMixed(t, file)
		for range 1 + g.IntN(3)*g.IntN(2) { // mostly one, as several hide each other
			m.change(g)
		}
		src := m.source(m.rules)
		if _, err := parse(t, src); err == nil && src != was.source(was.rules) {
			return m
		}
	}
	t.Fatalf("no change of %s is a P program", file)
	return nil
}
