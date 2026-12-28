package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/pogo-p/pogo/internal/config"
	"github.com/pogo-p/pogo/internal/lifecycle/gen"
	"github.com/pogo-p/pogo/internal/memory"
)

const modelDir = "p" // beside func main

// process is a program with what was found of it.
type process struct {
	*gen.Program
	answers []answer
	files   []gen.File
}

// answer is what was found of one question.
type answer struct {
	test string
	took time.Duration
	*gen.Verdict
}

// genCmd checks each func main it finds, and writes the P model it ends with beside it: p/lifecycle.p, or p/<part>/lifecycle.p.
// `//go:generate pogo gen` in the main package runs it.
func genCmd(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flags("gen", stderr)
	stale := fs.Bool("check", false, "write nothing; exit 1 if a model isn't what gen would write, for CI")
	verbose := fs.BoolP("verbose", "v", false, "say what each search came to")
	fs.StringSlice("follow", nil, "read the code of this module too, not only the program's own (repeatable)")
	config.BindAs(fs, "gen.follow", "follow")
	config.Flags(fs, true)
	if err := fs.Parse(args); err != nil {
		return parseExit(fs, err, args, stderr)
	}
	cfg, err := config.Load(".", fs)
	if err != nil {
		fail(stderr, err)
		return exitUsage
	}
	files := stdout // what it says of the files it writes
	if cfg.Output.Format == formatJSON {
		files = stderr
	}
	l := gen.Limits{Workers: runtime.GOMAXPROCS(0), Memory: memory.Budget(cfg.Gen.Memory, memory.Available, 2)}
	memory.SoftLimit(l.Memory)
	if *verbose {
		l.Log = func(f string, a ...any) { fmt.Fprintf(stderr, f+"\n", a...) }
	}
	code, traces := 0, map[string]bool{}
	mains, err := gen.Mains(".", cfg.Gen.Follow, argsOr(fs.Args(), ".")...)
	if err == nil && len(mains) == 0 {
		err = errors.New("gen: no func main to model (a library has no process)")
	}
	for _, name := range mains {
		if err != nil {
			break
		}
		var pr *process
		if pr, err = memory.Within(ctx, l.Memory, "gen.memory", func() (*process, error) { return solve(ctx, name, cfg.Gen.Follow, l) }); err == nil {
			var bad bool
			bad, err = pr.save(*stale, files, stderr)
			for _, a := range pr.answers {
				bad = a.report(stdout, stderr, cfg, pr.Path(), traces) || bad
			}
			if bad {
				code = exitFound
			}
		}
	}
	if ctx.Err() != nil {
		fmt.Fprintln(stderr, "pogo: interrupted")
		return exitInterrupted
	}
	if err != nil {
		fail(stderr, err)
		return exitUsage
	}
	return code
}

// solve asks whether the program ends once it is told to, and whether main leaves others at work.
func solve(ctx context.Context, name string, follow []string, l gen.Limits) (*process, error) {
	g, err := gen.Load(".", name, follow...)
	if err != nil {
		return nil, err
	}
	pr := &process{Program: g}
	if l.From, err = pr.written(); err != nil {
		return nil, err
	}
	ask := func(test string, g *gen.Program) (*gen.Verdict, error) {
		began := time.Now()
		v, err := g.Solve(ctx, l)
		if err == nil && !v.None {
			pr.answers = append(pr.answers, answer{test, time.Since(began), v})
		}
		return v, err
	}
	ends, err := ask("Shutdown", g)
	if err != nil {
		return nil, err
	}
	work, err := ask("Workers", g.Workers())
	if err != nil {
		return nil, err
	}
	pr.files = g.Files(ends, work)
	return pr, nil
}

// written are the models beside the program, as they are.
func (pr *process) written() (out [][]byte, err error) {
	root, err := os.OpenRoot(pr.Dir())
	if err != nil {
		return nil, err
	}
	defer func() { _ = root.Close() }()
	for _, name := range models(root) {
		if text, ok := generated(root, filepath.FromSlash(name)); ok {
			out = append(out, text)
		}
	}
	return out, nil
}

// generated is what's in the file, if gen wrote it.
func generated(root *os.Root, rel string) ([]byte, bool) {
	text, err := root.ReadFile(rel)
	return text, err == nil && bytes.HasPrefix(text, []byte(gen.Generated))
}

// models are the files where models may be.
func models(root *os.Root) []string {
	one, _ := fs.Glob(root.FS(), path.Join(modelDir, gen.ModelFile)) // the patterns are right
	parts, _ := fs.Glob(root.FS(), path.Join(modelDir, "*", gen.ModelFile))
	return append(one, parts...)
}

// save writes the models and removes those of parts that are no more; with stale it only says which it would, and is true for any.
func (pr *process) save(stale bool, stdout, stderr io.Writer) (outdated bool, err error) {
	wd, _ := os.Getwd()
	root, err := os.OpenRoot(pr.Dir()) // a link in a cloned repo can't lead out of it
	if err != nil {
		return false, err
	}
	defer func() { _ = root.Close() }()
	var rels []string
	for _, f := range pr.files {
		rel := filepath.Join(modelDir, f.Part, gen.ModelFile)
		rels = append(rels, rel)
		if stale {
			if was, err := root.ReadFile(rel); err != nil || !bytes.Equal(was, f.P) {
				fmt.Fprintf(stderr, "pogo: %s is out of date: run pogo gen\n", relTo(wd, filepath.Join(pr.Dir(), rel)))
				outdated = true
			}
			continue
		}
		if err := writeUnder(pr.Dir(), rel, f.P, 0o644); err != nil { // a source file, as readable as the Go beside it
			return false, err
		}
		fmt.Fprintln(stdout, relTo(wd, filepath.Join(pr.Dir(), rel)))
	}
	for _, name := range models(root) {
		rel := filepath.FromSlash(name)
		if _, ok := generated(root, rel); !ok || slices.Contains(rels, rel) {
			continue
		}
		file := relTo(wd, filepath.Join(pr.Dir(), rel))
		if stale {
			fmt.Fprintf(stderr, "pogo: %s is of a part that is no more: run pogo gen\n", file)
			outdated = true
			continue
		}
		if err := root.Remove(rel); err != nil {
			return false, err
		}
		_ = root.Remove(filepath.Dir(rel)) // if nothing else is in it
		fmt.Fprintf(stdout, "%s removed\n", file)
	}
	return outdated, nil
}

// verdicts are the kinds of a gen.Verdict in --format json.
var verdicts = map[string]string{gen.Proven: "proven", gen.Limited: "limited", gen.Tested: "tested", gen.CantTell: "unknown",
	gen.Possible: "possible", gen.Bug: "bug"}

// json prints a as a line of JSON; trace is its trace file, if it has one.
func (a answer) json(w io.Writer, program, trace string) {
	_ = json.NewEncoder(w).Encode(struct {
		Program string   `json:"program"` // import path
		Test    string   `json:"test"`
		Verdict string   `json:"verdict"`
		Msg     string   `json:"msg,omitempty"`
		Steps   []string `json:"steps,omitempty"` // what the program did
		End     string   `json:"end,omitempty"`   // how what is in Last ends
		Last    []string `json:"last,omitempty"`
		Limits  []string `json:"limits,omitempty"` // there may be more of these than the search had
		Assumed []string `json:"assumed,omitempty"`
		States  int      `json:"states"`
		Seconds float64  `json:"seconds"`
		Trace   string   `json:"traceFile,omitempty"`
	}{program, a.test, verdicts[a.Kind], a.Story.What, a.Story.Steps, a.Story.End, a.Story.Last, a.Limits, a.Took(), a.States, a.took.Seconds(), trace})
}

// report prints a; bad: something was found, or can't be told.
func (a answer) report(stdout, stderr io.Writer, cfg *config.Config, program string, traces map[string]bool) (bad bool) {
	name := path.Base(program) + "." + a.test
	possible, file := "", ""
	if a.Kind == gen.Possible {
		possible = "possible: "
	}
	found := a.Kind == gen.Possible || a.Kind == gen.Bug
	if found {
		body := fmt.Sprintf("%s: %s%s\n\n%s%s\n", name, possible, a.Story.What, a.Story.TraceHead(), strings.Join(a.Trace, "\n"))
		var err error
		if file, err = saveTrace(cfg, name, body, traces); err != nil {
			fail(stderr, fmt.Errorf("writing trace: %w", err))
		}
	}
	if cfg.Output.Format == formatJSON {
		a.json(stdout, program, file)
		return found || a.Kind == gen.CantTell
	}
	how := fmt.Sprintf("(%d states, %s)", a.States, a.took.Round(100*time.Millisecond))
	taking := ""
	if len(a.Took()) > 0 {
		taking = ", if what the model's header lists comes to an end"
	}
	switch a.Kind {
	case gen.Proven:
		fmt.Fprintf(stdout, "ok   %s: proven: every schedule explored to its end%s %s\n", name, taking, how)
		return false
	case gen.Limited:
		fmt.Fprintf(stdout, "ok   %s: proven within limits%s; there may be %s %s\n", name, taking, strings.Join(a.Limits, ", "), how)
		return false
	case gen.Tested:
		fmt.Fprintf(stdout, "ok   %s: tested, not proven: stopped at the memory limit (gen.memory) before the search finished %s\n", name, how)
		return false
	case gen.CantTell:
		fmt.Fprintf(stdout, "FAIL %s: %s %s\n", name, a.Story.What, how)
		return true
	}
	if file != "" {
		wd, _ := os.Getwd()
		file = "; trace: " + relTo(wd, file)
	}
	fmt.Fprintf(stdout, "BUG  %s: %s%s %s%s\n", name, possible, a.Story.What, how, file)
	a.Story.WriteEnd(stdout)
	return true
}
