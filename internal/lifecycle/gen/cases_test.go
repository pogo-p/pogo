package gen

import (
	"runtime"
	"strings"
	"testing"
)

const casesProgram = `package main

import ("context"; "os/signal"; "syscall")

type closer interface { Close() }

type stuck struct{}

func (stuck) Close() { select {} }

var held any
var spare closer = stuck{}

BELOW

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	BODY
}
`

const handlers = `
type own interface { ServeHTTP(http.ResponseWriter, *http.Request) }

func hang(http.ResponseWriter, *http.Request) { select {} }
func fine(http.ResponseWriter, *http.Request) {}
func wrap(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { next.ServeHTTP(w, r) })
}
`

// TestCases are programs whose verdict was once wrong, and those next to them.
func TestCases(t *testing.T) {
	const under = "up, end := context.WithCancel(context.Background()); down, off := context.WithCancel(up); defer off()\n"
	for _, tc := range []struct{ name, want, below, body string }{
		// one waits on a context, a goroutine that ends what is over it is left out
		{"under one that is ended", Proven, "", under + "go func() { <-ctx.Done(); end() }(); <-down.Done()"},
		{"under one that isn't", Bug, "", under + "_ = end; go func() { <-ctx.Done() }(); <-down.Done()"},
		{"far under one that is ended", Proven, "", under + "low, no := context.WithCancel(down); defer no(); <-ctx.Done(); go end(); <-low.Done()"},
		// what is under a context that ended knows it later than who waits for that one
		{"looked at too early", Bug, "", under + "never := make(chan int); <-ctx.Done(); go end(); <-up.Done(); if down.Err() == nil { <-never }"},
		{"looked at by another", Bug, "", under + `done := make(chan int)
			go func() { <-up.Done(); if down.Err() == nil { return }; close(done) }(); <-ctx.Done(); end(); <-done`},
		{"with a default", Bug, "", under + `done := make(chan int)
			go func() { <-up.Done(); select { case <-down.Done(): default: return }; close(done) }(); <-ctx.Done(); end(); <-done`},
		{"made when it had ended", Bug, "", under + `never := make(chan int); <-ctx.Done(); go end(); <-up.Done()
			low, no := context.WithCancel(down); defer no(); if low.Err() == nil { <-never }`},
		{"waited for first", Proven, "", under + "never := make(chan int); <-ctx.Done(); go end(); <-down.Done(); if up.Err() == nil { <-never }"},
		{"ended by who looks", Proven, "", under + "never := make(chan int); <-ctx.Done(); end(); if down.Err() == nil { <-never }"},

		{"go close", Proven, "", "c := make(chan int); <-ctx.Done(); go close(c); <-c"},
		{"go close twice", Bug, "", "c := make(chan int); close(c); go close(c); <-ctx.Done()"},
		{"go close of nil", Bug, "", "var c chan int; go close(c); <-ctx.Done()"},

		{"asserted to an interface", Bug, "", "<-ctx.Done(); held = stuck{}; if c, ok := held.(closer); ok { c.Close() }"},
		{"asserted, and must be", Bug, "", "<-ctx.Done(); held = stuck{}; held.(closer).Close()"},
		{"switched on", Bug, "", "<-ctx.Done(); held = stuck{}; switch c := held.(type) { case closer: c.Close() }"},
		{"another type held", Proven, "", "<-ctx.Done(); held = 1; if c, ok := held.(closer); ok { c.Close() }"},
		{"held as it is", Bug, "", "<-ctx.Done(); spare.Close()"},

		{"a handler called", Bug, handlers, "<-ctx.Done(); http.HandlerFunc(hang).ServeHTTP(nil, nil)"},
		{"as a function", Bug, handlers, "h := http.HandlerFunc(hang); <-ctx.Done(); h(nil, nil)"},
		{"in the library's interface", Bug, handlers, "var h http.Handler = http.HandlerFunc(hang); <-ctx.Done(); h.ServeHTTP(nil, nil)"},
		{"in one of its own", Bug, handlers, "var h own = http.HandlerFunc(hang); <-ctx.Done(); h.ServeHTTP(nil, nil)"},
		{"wrapped twice", Bug, handlers, "<-ctx.Done(); wrap(wrap(http.HandlerFunc(hang))).ServeHTTP(nil, nil)"},
		{"wrapped twice, and ends", Proven, handlers, "<-ctx.Done(); wrap(wrap(http.HandlerFunc(fine))).ServeHTTP(nil, nil)"},

		{"sort.Slice of any length", Bug, "", "<-ctx.Done(); sort.Slice(os.Args, func(i, j int) bool { select {} })"},
		{"slices.SortFunc of any length", Bug, "", "<-ctx.Done(); slices.SortFunc(os.Args, func(a, b string) int { select {} })"},
		{"sort.Slice that compares", Proven, "", "<-ctx.Done(); sort.Slice(os.Args, func(i, j int) bool { return os.Args[i] < os.Args[j] })"},
		{"sort.Slice of one", Proven, "", "<-ctx.Done(); sort.Slice([]int{1}, func(i, j int) bool { select {} })"},

		{"room for each argument", Proven, "", "c := make(chan int, len(os.Args)); c <- 1; <-ctx.Done()"},
		{"room for each but the name", Bug, "", "c := make(chan int, len(os.Args)-1); c <- 1; <-ctx.Done()"},

		{"asked for arguments twice", Proven, "", "c := make(chan int, 1); if len(os.Args) > 1 { c <- 1 }; if len(os.Args) > 1 { <-c }; <-ctx.Done()"},
		{"arguments set", Proven, "", `os.Args = []string{"a", "b"}; if len(os.Args) == 1 { select {} }; <-ctx.Done()`},

		{"a function in an array", Bug, "", "var fs [2]func(); fs[0] = func() { select {} }; fs[0](); <-ctx.Done()"},

		// what a goroutine does at its end is nothing to go by when it may never come there
		{"closed after a goroutine that never ends", Proven, "", "c := make(chan int); go func() { defer close(c); select {} }(); close(c); <-ctx.Done()"},
		{"closed before a goroutine that never ends", Proven, "", "c := make(chan int); close(c); go func() { defer close(c); select {} }(); <-ctx.Done()"},
		{"closed after one that ends", Bug, "", "c := make(chan int); go func() { defer close(c); <-ctx.Done() }(); <-ctx.Done(); close(c)"},
		{"done after a goroutine that never ends", Proven, "", "var wg sync.WaitGroup; wg.Add(1); go func() { defer wg.Done(); select {} }(); wg.Done(); <-ctx.Done()"},
		{"done after one that ends", Bug, "", "var wg sync.WaitGroup; wg.Add(1); go func() { defer wg.Done(); <-ctx.Done() }(); wg.Done(); <-ctx.Done()"},
		{"a goroutine of a goroutine exits", Proven, "", "go func() { go func() { <-ctx.Done(); os.Exit(1) }(); select {} }(); select {}"},

		{"SIGINT ignored, then listened to", Bug, "", "c := make(chan os.Signal, 1); signal.Ignore(syscall.SIGINT); signal.Notify(c, syscall.SIGINT); select { case <-ctx.Done(): case <-c: select {} }"},
		{"SIGTERM and SIGINT ignored in turn", Bug, "", "signal.Ignore(syscall.SIGTERM); signal.Ignore(syscall.SIGINT); <-ctx.Done()"},
		{"SIGINT ignored", Proven, "", "signal.Ignore(syscall.SIGINT); <-ctx.Done()"},
		{"SIGTERM ignored", Bug, "", "signal.Ignore(syscall.SIGTERM); <-ctx.Done()"},
		{"SIGTERM to itself", Proven, "", "<-ctx.Done(); stop(); _ = syscall.Kill(os.Getpid(), syscall.SIGTERM); select {}"},
		{"SIGTERM to itself, listened to", Bug, "", "<-ctx.Done(); _ = syscall.Kill(syscall.Getpid(), syscall.SIGTERM); select {}"},
		{"SIGTERM to itself, ignored", Bug, "", "<-ctx.Done(); signal.Ignore(syscall.SIGTERM); _ = syscall.Kill(os.Getpid(), syscall.SIGTERM); select {}"},
		{"SIGKILL to itself", Proven, "", "<-ctx.Done(); _ = syscall.Kill(os.Getpid(), syscall.SIGKILL); select {}"},
		{"SIGTERM to another", Bug, "", "<-ctx.Done(); stop(); _ = syscall.Kill(os.Getppid(), syscall.SIGTERM); select {}"},

		{"a pipe written to", Proven, "", "r, w, _ := os.Pipe(); _, _ = w.Write([]byte{1}); _, _ = r.Read(make([]byte, 1)); <-ctx.Done()"},
		{"a pipe written to later", Proven, "", `r, w, _ := os.Pipe(); done := make(chan int)
			go func() { defer close(done); _, _ = r.Read(make([]byte, 1)) }(); <-ctx.Done(); _, _ = w.Write([]byte{1}); <-done`},
		{"a pipe nobody writes to", Bug, "", "r, w, _ := os.Pipe(); _, _ = r.Read(make([]byte, 1)); _ = w; <-ctx.Done()"},
		{"a pipe read once more", Bug, "", `r, w, _ := os.Pipe(); _, _ = w.Write([]byte{1}); b := make([]byte, 1)
			_, _ = r.Read(b); _, _ = r.Read(b); <-ctx.Done()`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if runtime.GOOS == "windows" && strings.Contains(tc.body, "syscall.Kill") {
				t.Skip("Windows has no syscall.Kill")
			}
			src := importing(strings.NewReplacer("BELOW", tc.below, "BODY", tc.body).Replace(casesProgram), "net/http", "os", "slices", "sort", "sync")
			if v := solve(t, program(t, src)); v.Kind != tc.want {
				t.Errorf("%s, not %s: %s\n%s", v.Kind, tc.want, v.Why, strings.Join(v.Trace, "\n"))
			}
		})
	}
}

// TestPanicSays: the text of a panic is told, whatever runs before it ends the process.
func TestPanicSays(t *testing.T) {
	v := solve(t, program(t, `package main

import ("context"; "os/signal"; "sync"; "syscall")

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { <-ctx.Done(); wg.Done() }()
	defer wg.Wait()
	panic("a \"b\" {0} \\ {")
}
`))
	if want := `panic: a "b" (0) \ (`; v.Kind != Bug || !strings.Contains(v.Why, want) {
		t.Errorf("%s: %s, without %s", v.Kind, v.Why, want)
	}
}

// TestLogs: a write to a file is nothing that others can tell, so a program's logging stays out of its model.
func TestLogs(t *testing.T) {
	v := solve(t, program(t, `package main

import ("context"; "log/slog"; "os"; "os/signal"; "syscall")

func work(l *slog.Logger, i int) { l.Info("work", "i", i); slog.Error("no", "i", i) }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	l := slog.New(slog.NewJSONHandler(os.Stdout, nil))
	slog.SetDefault(l)
	for i := 0; ctx.Err() == nil; i++ { work(l, i) }
}
`))
	if v.Kind != Proven || strings.Contains(string(v.Parts[0].Model.P), " main.work: ") {
		t.Errorf("%s, or work is in the model", v.Kind)
	}
}
