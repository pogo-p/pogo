// dev checks programs: dev [flags] <dir> ...
package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	trace "runtime/debug"
	"runtime/pprof"
	"strings"
	"time"

	"github.com/pogo-p/pogo/internal/lifecycle/gen"
	"github.com/pogo-p/pogo/internal/memory"
)

func main() {
	workers := flag.Int("w", 1, "workers")
	mem := flag.Uint64("mem", 1500, "memory for the search, MB")
	limit := flag.Duration("t", 20*time.Second, "time for each program")
	goroutines := flag.Int("goroutines", 0, "of one kind at once, where nothing says how many there are; 0: 2, and more where that is little work")
	requests := flag.Int("requests", 0, "to a server at once; 0: 2")
	out := flag.String("o", "", "write m.p, trace.txt and log.txt of each program into this folder, by its name")
	base := flag.String("base", "", "names are the folders' paths from here")
	why := flag.Bool("why", false, "list the data and branches in the model")
	rounds := flag.Bool("rounds", false, "write every round's r<n>.p and r<n>.txt")
	keep := flag.String("keep", "", "data in the model from the start, by name, with | between")
	work := flag.Bool("work", false, "whether main leaves others at work, and not whether the process ends")
	follow := flag.String("follow", "", "modules whose code counts as the program's, with , between")
	cpu := flag.String("cpu", "", "write a CPU profile to this file")
	debug := flag.Bool("debug", false, "traces say more")
	flag.Parse()
	if *cpu != "" {
		f, err := os.Create(*cpu) //nolint:gosec // the developer's own file
		must(err)
		must(pprof.StartCPUProfile(f))
		time.AfterFunc(*limit, pprof.StopCPUProfile) // the analysis may take longer
		defer pprof.StopCPUProfile()
	}
	for _, dir := range flag.Args() {
		name, err := filepath.Rel(*base, dir)
		if err != nil || *base == "" {
			name = filepath.Base(dir)
		}
		var log strings.Builder
		say := func(f string, a ...any) { fmt.Fprintf(&log, f+"\n", a...) }
		t := time.Now()
		l := gen.Limits{Workers: *workers, Memory: *mem << 20, Time: *limit, Log: say, Goroutines: *goroutines, Requests: *requests}
		if *keep != "" {
			l.Keep = strings.Split(*keep, "|")
		}
		runtime.GOMAXPROCS(max(2, *workers))
		memory.SoftLimit(l.Memory)
		if *rounds {
			d := filepath.Join(*out, name)
			must(os.MkdirAll(d, 0o750))
			l.Round = func(n int, m *gen.Model, trace []string) {
				must(os.WriteFile(filepath.Join(d, fmt.Sprintf("r%d.p", n)), m.P, 0o600))
				must(os.WriteFile(filepath.Join(d, fmt.Sprintf("r%d.txt", n)), []byte(strings.Join(trace, "\n")), 0o600))
			}
		}
		v, err := one(dir, l, *debug, *work, strings.FieldsFunc(*follow, func(r rune) bool { return r == ',' }))
		if err != nil {
			fmt.Println(name, "GENFAIL", strings.ReplaceAll(err.Error(), "\n", " "))
		} else {
			fmt.Printf("%s %s %d states %d rounds %.1fs %s%s\n", name, v.Kind, v.States, v.Rounds, time.Since(t).Seconds(), v.Why, strings.Join(v.Limits, ", "))
		}
		if *out == "" || v == nil {
			continue
		}
		d := filepath.Join(*out, name)
		must(os.RemoveAll(d))
		must(os.MkdirAll(d, 0o750))
		for _, s := range v.Took() {
			say("taken for granted: %s", s)
		}
		for i, t := range v.Parts {
			if t.Model == nil {
				continue
			}
			say("part %d %s %s: %d states, %d kept", i, t.Name, t.Kind, t.States, len(t.Kept))
			if *why {
				for _, s := range t.Model.Kept {
					say("%s", s)
				}
			}
			must(os.WriteFile(filepath.Join(d, fmt.Sprintf("m%d.p", i)), t.Model.P, 0o600))
		}
		must(os.WriteFile(filepath.Join(d, "story.txt"), []byte(fmt.Sprintf("%s\n%s\n%s\n%s\n", v.Story.What, strings.Join(v.Story.Steps, "\n"), v.Story.End, strings.Join(v.Story.Last, "\n"))), 0o600))
		must(os.WriteFile(filepath.Join(d, "trace.txt"), []byte(strings.Join(v.Trace, "\n")), 0o600))
		must(os.WriteFile(filepath.Join(d, "log.txt"), []byte(log.String()), 0o600))
	}
}

func one(dir string, l gen.Limits, debug, work bool, follow []string) (v *gen.Verdict, err error) {
	defer func() {
		if r := recover(); r != nil {
			trace.PrintStack()
			err = fmt.Errorf("panic: %v", r)
		}
	}()
	g, err := gen.Load(dir, ".", follow...)
	if err != nil {
		return nil, err
	}
	if g.Debug = debug; work {
		g = g.Workers()
	}
	return g.Solve(context.Background(), l)
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
