package gen

import (
	"fmt"
	"io"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// Story is a failing schedule of a model, told by the program's own lines.
type Story struct {
	What  string
	Steps []string // what the goroutines waited for that then went on, in turn
	End   string   // what those in Last do at the end
	Last  []string
}

const (
	stillWaiting = "Still waiting"
	goingRound   = "Going round for good"
	cutOff       = "Cut off when main returned"

	maxLast   = 5 // the trace file has them all
	lastSteps = 3
)

// TraceHead begins a trace file: the story, and a heading for the model's own steps, which follow it. Empty without a story.
func (s Story) TraceHead() string {
	if s.What == "" {
		return ""
	}
	var w strings.Builder
	list := func(title string, lines []string) {
		if len(lines) > 0 {
			fmt.Fprintf(&w, "%s:\n  %s\n\n", title, strings.Join(lines, "\n  "))
		}
	}
	list("What the program did", s.Steps)
	list(s.End, s.Last)
	w.WriteString("The model's steps:\n")
	return w.String()
}

// WriteEnd prints how a failing schedule ended: what waits or goes round for good in a hang, else the last steps.
func (s Story) WriteEnd(w io.Writer) {
	if len(s.Last) == 0 {
		for _, line := range s.Steps[max(0, len(s.Steps)-lastSteps):] {
			fmt.Fprintln(w, "     last:", line)
		}
		return
	}
	for i, line := range s.Last {
		if i == maxLast {
			fmt.Fprintf(w, "     and %d more, see the trace\n", len(s.Last)-i)
			break
		}
		fmt.Fprintf(w, "     %s: %s\n", strings.ToLower(s.End), line)
	}
}

var stepLine = regexp.MustCompile(`(?m)^ *if \(pc == (\d+)\) \{.*?\} // (\S+:\d+)( .*)?$`)

// linesOf are the program's own lines in model's comments, by step.
func linesOf(model string) map[int]string {
	out := map[int]string{}
	for _, m := range stepLine.FindAllStringSubmatch(model, -1) {
		if pc, _ := strconv.Atoi(m[1]); m[3] != "" {
			out[pc%waitStep] = m[2] + m[3]
		}
	}
	return out
}

// StoryOf tells trace, a schedule of a model that gen wrote, which fails with msg.
func StoryOf(model, msg string, trace []string) Story {
	lines := linesOf(model)
	out := Story{What: inWords(msg, trace)}
	var frames []int // of the one that is told of, from the inside
	end := stillWaiting
	last := func() {
		for _, pc := range frames {
			if l := lines[pc%waitStep]; l != "" {
				out.End, out.Last = end, append(out.Last, l)
				break
			}
		}
		frames = nil
	}
	round := len(trace) - len(cycle(msg, trace))
	for i, l := range trace {
		add := func(s string) {
			to := &out.Steps
			if round > 0 && i >= round {
				out.End, to = goingRound, &out.Last
			}
			if n := len(*to); s != "" && (n == 0 || (*to)[n-1] != s) {
				*to = append(*to, s)
			}
		}
		if strings.Contains(l, " announces eSignal") {
			add("the stop signal comes")
		}
		_, s, ok := strings.Cut(l, " prints ")
		if !ok {
			continue
		}
		var g, n, lv, pc, by, soon, ours int
		if k, _ := fmt.Sscanf(s, "step %d %d %d %d %d %d %d", &g, &n, &lv, &pc, &by, &soon, &ours); k == 7 {
			add(lines[ours%waitStep])
		} else if k, _ := fmt.Sscanf(s, "stuck at %d", &pc); k == 1 {
			last()
			frames = []int{pc}
		} else if k, _ := fmt.Sscanf(s, "stuck under %d", &pc); k == 1 {
			frames = append(frames, pc)
		} else if k, _ := fmt.Sscanf(s, "lost under %d", &pc); k == 1 {
			frames = slices.Insert(frames, 0, pc)
		} else if at, what, ok := panics(s); ok {
			add(strings.TrimSpace(lines[at%waitStep] + " panics: " + what))
		} else if s == mainGone {
			add(s)
			end = cutOff
		}
	}
	last()
	if out.End == goingRound { // each once
		slices.Sort(out.Last)
		out.Last = slices.Compact(out.Last)
	}
	return out
}

const mainGone = "main has returned" // in core.p

// cycle is the end of trace that goes round for ever, if msg says that it does.
func cycle(msg string, trace []string) []string {
	n := 0
	if _, a, ok := strings.Cut(msg, "a fair cycle "); ok {
		_, _ = fmt.Sscanf(strings.TrimPrefix(strings.TrimPrefix(a, "through "), "of "), "%d", &n)
	}
	for i, line := range slices.Backward(trace) {
		if n > 0 && strings.Contains(line, " dequeues eStep ") {
			if n--; n == 0 {
				return trace[i:]
			}
		}
	}
	return nil
}

// panics reads what a model prints of a panic: where, and with what.
func panics(s string) (pc int, what string, ok bool) {
	n, _ := fmt.Sscanf(s, "panics at %d:", &pc)
	_, what, _ = strings.Cut(s, ": ")
	return pc, what, n == 1
}

var plainly = regexp.MustCompile(`^(\S+:\d+:\d+: )?(assertion failed: )?(possible: )?`)

// inWords is what a checker's message says of the program, and trace where that leaves it out.
func inWords(msg string, trace []string) string {
	if strings.HasPrefix(msg, "liveness: ") {
		return "the process never exits"
	}
	msg = plainly.ReplaceAllString(msg, "")
	if msg != "panic: " {
		return msg
	}
	for _, l := range slices.Backward(trace) { // a deferred call came after
		_, s, _ := strings.Cut(l, " prints ")
		if _, what, ok := panics(s); ok {
			return msg + what
		}
	}
	return strings.TrimSuffix(msg, ": ")
}
