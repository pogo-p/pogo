package p_test

import (
	"maps"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/pogo-p/pogo/internal/p"
	"github.com/pogo-p/pogo/internal/pload"
)

// Benchmarks for a performance baseline: `go test -run '^$' -bench . -count 10 ./internal/p | tee new.txt`, then
// `benchstat old.txt new.txt`. One worker and fixed seeds, so every run does the same work.

// benchSchedules times run, which returns the schedules it ran, and reports schedules/s and allocations.
func benchSchedules(b *testing.B, run func() int) {
	b.ReportAllocs()
	n := 0
	for b.Loop() {
		n += run()
	}
	b.ReportMetric(float64(n)/b.Elapsed().Seconds(), "schedules/s")
}

// checkProgram runs every test of prog, stopping each at its first bug, and returns the schedules run.
func checkProgram(b *testing.B, prog *p.Program, o p.Options) int {
	n := 0
	for tc, err := range prog.Checks() {
		if err != nil {
			b.Fatal(err)
		}
		n += prog.Check(b.Context(), tc, o).Schedules
	}
	return n
}

// BenchmarkRegressions checks P's Correct and DynamicError regression programs, grouped by feature folder, at 100
// schedules of 1000 steps.
func BenchmarkRegressions(b *testing.B) {
	groups := map[string][]*p.Program{}
	for dir := range regressionDirs(b) {
		prog, err := pload.Load([]string{dir}, nil)
		if err != nil {
			b.Fatal(err)
		}
		rel, _ := filepath.Rel(regressionRoot, dir)
		g, _, _ := strings.Cut(filepath.ToSlash(rel), "/")
		groups[g] = append(groups[g], prog)
	}
	for _, g := range slices.Sorted(maps.Keys(groups)) {
		b.Run(g, func(b *testing.B) {
			benchSchedules(b, func() int {
				n := 0
				for _, prog := range groups[g] {
					n += checkProgram(b, prog, p.Options{Schedules: 100, MaxSteps: 1000, Workers: 1})
				}
				return n
			})
		})
	}
}

// BenchmarkTutorials checks every test of each P tutorial at 10 schedules of 10000 steps, P's tutorial setting.
func BenchmarkTutorials(b *testing.B) {
	for _, tu := range tutorials {
		prog := loadTutorial(b, tu.dir, tu.include)
		b.Run(strings.ReplaceAll(tu.dir, "/", "_"), func(b *testing.B) {
			benchSchedules(b, func() int { return checkProgram(b, prog, p.Options{Schedules: 10, MaxSteps: 10000, Workers: 1}) })
		})
	}
}

// BenchmarkParallel checks Raft at 80 schedules on one worker per CPU (go test -cpu sets how many).
func BenchmarkParallel(b *testing.B) {
	prog := loadTutorial(b, "6_Raft", nil)
	o := p.Options{Schedules: 80, MaxSteps: 10000, Workers: runtime.GOMAXPROCS(0)}
	benchSchedules(b, func() int { return checkProgram(b, prog, o) })
}

// BenchmarkLoad parses, resolves and type checks every regression program, including the static errors.
func BenchmarkLoad(b *testing.B) {
	dirs := slices.Sorted(maps.Keys(regressionDirs(b, "Correct", "DynamicError", "StaticError")))
	b.ReportAllocs()
	for b.Loop() {
		for _, d := range dirs {
			_, _ = pload.Load([]string{d}, nil)
		}
	}
}
