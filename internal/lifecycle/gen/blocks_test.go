package gen

import (
	"flag"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// blocks are the ways to wait for another goroutine: r and x are a *T.
var blocks = []struct {
	name, is, set, wait, end string
	twice                    string // what a second end does: crash, fine, or hangs the one who does it
	never                    bool   // no end is enough
}{
	{"receive", "c chan int", "x.c = make(chan int)", "<-r.c", "close(r.c)", "crash", false},
	{"receive one", "c chan int", "x.c = make(chan int)", "<-r.c", "r.c <- 1", "hangs", false},
	{"range", "c chan int", "x.c = make(chan int)", "for range r.c {}", "close(r.c)", "crash", false},
	{"range of one", "c chan int", "x.c = make(chan int)", "for range r.c {}", "r.c <- 1", "hangs", true},
	{"send", "c chan int", "x.c = make(chan int)", "r.c <- 1", "<-r.c", "hangs", false},
	{"send to a full one", "c chan int", "x.c = make(chan int, 1); x.c <- 1", "r.c <- 2", "<-r.c", "fine", false},
	{"select", "c, d chan int", "x.c, x.d = make(chan int), make(chan int)", "select { case <-r.c: case r.d <- 1: }", "<-r.d", "hangs", false},
	{"nil channel", "c, d chan int", "x.c = make(chan int)", "<-r.d", "close(r.c)", "crash", true},
	{"WaitGroup", "wg sync.WaitGroup", "x.wg.Add(1)", "r.wg.Wait()", "r.wg.Done()", "crash", false},
	{"Mutex", "mu sync.Mutex", "x.mu.Lock()", "r.mu.Lock()", "r.mu.Unlock()", "crash", false},
	{"RLock", "mu sync.RWMutex", "x.mu.Lock()", "r.mu.RLock()", "r.mu.Unlock()", "crash", false},
	{"Lock behind a reader", "mu sync.RWMutex", "x.mu.RLock()", "r.mu.Lock()", "r.mu.RUnlock()", "crash", false},
	{"Cond", "mu sync.Mutex; c *sync.Cond; ok bool", "x.c = sync.NewCond(&x.mu)", "r.mu.Lock(); for !r.ok { r.c.Wait() }; r.mu.Unlock()", "r.mu.Lock(); r.ok = true; r.c.Broadcast(); r.mu.Unlock()", "fine", false},
	{"Cond alone", "mu sync.Mutex; c *sync.Cond", "x.c = sync.NewCond(&x.mu)", "time.Sleep(time.Millisecond); r.mu.Lock(); r.c.Wait(); r.mu.Unlock()", "r.c.Broadcast()", "fine", true},
	{"context", "ctx context.Context; end func()", "x.ctx, x.end = context.WithCancel(context.Background())", "<-r.ctx.Done()", "r.end()", "fine", false},
	{"poll", "ok atomic.Bool", "", "for !r.ok.Load() { time.Sleep(time.Millisecond) }", "r.ok.Store(true)", "fine", false},
	{"poll under a lock", "mu sync.Mutex; n int", "", "for { r.mu.Lock(); n := r.n; r.mu.Unlock(); if n > 0 { break }; time.Sleep(time.Millisecond) }", "r.mu.Lock(); r.n++; r.mu.Unlock()", "fine", false},
	{"pipe", "in *io.PipeReader; out *io.PipeWriter", "x.in, x.out = io.Pipe()", "r.in.Read(make([]byte, 1))", "r.out.Close()", "fine", false},
	{"Accept", "l net.Listener", `x.l, _ = net.Listen("tcp", "127.0.0.1:0")`, "r.l.Accept()", "r.l.Close()", "fine", false},
	{"Once", "o sync.Once; c chan int", "x.c = make(chan int); in := make(chan int); go x.o.Do(func() { close(in); <-x.c }); <-in", "r.o.Do(func() {})", "close(r.c)", "crash", false},
}

// endings are how another goroutine ends that; ends: it does.
var endings = []struct {
	name, src string
	ends      bool
}{
	{"after the signal", "go func() { r := AT; <-ctx.Done(); END }()", true},
	{"at once", "go func() { r := AT; END }()", true},
	{"deferred", "go func() { r := AT; defer func() { END }(); <-ctx.Done() }()", true},
	{"by a timer", "time.AfterFunc(time.Millisecond, func() { r := AT; END })", true},
	{"by the context", "context.AfterFunc(ctx, func() { r := AT; END })", true},
	{"nested", "go func() { go func() { r := AT; END }() }()", true},
	{"never", "", false},
	{"on one path", `go func() { r := AT; <-ctx.Done(); if os.Getenv("POGO_NONE") != "" { END } }()`, false},
	{"of another one", "go func() { r := other; <-ctx.Done(); END }()", false},
	{"after a panic", `go func() { defer func() { _ = recover() }(); r := AT; <-ctx.Done(); if ctx.Err() != nil { panic("no") }; END }()`, false},
	{"after what waits", "go func() { r := AT; <-waited; END }()", false},
	{"twice", "go func() { r := AT; END; END }()", true},
}

// wheres are where it waits; left: main doesn't wait for that.
var wheres = []struct {
	name, src string
	left      bool
}{
	{"main", "<-ctx.Done(); r := AT; WAIT", false},
	{"main at once", "r := AT; WAIT; <-ctx.Done()", false},
	{"deferred", "r := AT; defer func() { WAIT }(); <-ctx.Done()", false},
	{"goroutine", "var wg sync.WaitGroup; wg.Add(1); go func() { defer wg.Done(); r := AT; WAIT }(); wg.Wait()", false},
	{"closes a channel", "done := make(chan int); go func() { defer close(done); r := AT; WAIT }(); <-ctx.Done(); <-done", false},
	{"nested", "done := make(chan int); go func() { var wg sync.WaitGroup; wg.Go(func() { r := AT; WAIT }); wg.Wait(); close(done) }(); <-done", false},
	{"timer", "done := make(chan int); time.AfterFunc(time.Millisecond, func() { r := AT; WAIT; close(done) }); <-done", false},
	{"callback", "r := AT; slices.ContainsFunc([]int{1}, func(int) bool { WAIT; return true })", false},
	{"left out", "go func() { r := AT; WAIT }(); <-ctx.Done()", true},
}

// reaches are more ways than places to come to x.
var reaches = append([]struct{ name, has, at string }{
	{"interface", "x := new(T); var h holder = holds{x}", "h.get()"},
	{"embedded", "x := new(T); e := struct{ *T }{x}", "e.T"},
	{"atomic", "x := new(T); var p atomic.Pointer[T]; p.Store(x)", "p.Load()"},
	{"sync.Map", "x := new(T); var m sync.Map; m.Store(1, x)", "func() *T { v, _ := m.Load(1); return v.(*T) }()"},
	{"context value", "x := new(T); with := context.WithValue(ctx, key{}, x)", "with.Value(key{}).(*T)"},
	{"generic", "x := new(T)", "same(x)"},
}, places...)

// reachDecls are what reaches need beside T.
const reachDecls = `
type hub struct { n int; x T }
type holder interface { get() *T }
type holds struct { t *T }
func (h holds) get() *T { return h.t }
type key struct{}
func same[E any](e E) E { return e }

var g T
var gp = new(T)
`

const blockProgram = `package main

type T struct { IS }
` + reachDecls + `
func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	other, waited := new(T), make(chan int)
	{ x := other; _ = x; SET }
	HAS
	_, _, _ = ctx, x, waited
	SET
	ENDER
	WHERE
}
`

type blockCase struct {
	name, src string
	hangs     bool // or crashes
	rare      bool // seldom seen for real
	served    bool // it answers HTTP at POGO_ADDR
	client    bool // it hangs only as long as the client stays, which pogo takes to end
}

// blockCases have every two of the four columns together, and the first three all.
func blockCases() (out []blockCase) {
	for i, b := range blocks {
		for j, e := range endings {
			for k, w := range wheres {
				r := reaches[(i+2*j+5*k)%len(reaches)]
				c := blockCase{name: strings.Join([]string{b.name, e.name, w.name, r.name}, "/")}
				crash := e.name == "twice" && b.twice == "crash"
				c.hangs = crash || !w.left && (b.never || !e.ends)
				c.rare = crash && b.name != "receive" && b.name != "range" && b.name != "nil channel" || b.name == "Cond alone"
				c.src = strings.NewReplacer("IS", b.is, "SET", b.set, "HAS", r.has, "ENDER", e.src, "WHERE", w.src).Replace(blockProgram)
				c.src = strings.NewReplacer("AT", r.at, "WAIT", b.wait+"; close(waited)", "END", b.end).Replace(c.src)
				c.src = importing(c.src, tablePkgs...)
				out = append(out, c)
			}
		}
	}
	return out
}

// tablePkgs are what the tables' programs may use.
var tablePkgs = []string{"bufio", "context", "io", "log", "net", "net/http", "os", "os/signal", "runtime", "slices", "sync", "sync/atomic", "syscall", "time"}

var allBlocks = flag.Bool("blocks.all", false, "the tables of programs: all of each, not some")

// some are every nth of the cases, or all; n has no factor in common with the columns.
func some(cs []blockCase, n int) (out []blockCase) {
	for i, c := range cs {
		if *allBlocks || i%n == 0 {
			out = append(out, c)
		}
	}
	return out
}

// TestBlocks: whatever blocks, whatever ends it, wherever that is and however it is reached.
func TestBlocks(t *testing.T) {
	proved(t, some(blockCases(), nth(7, 61)))
}

// nth: one case in so many is looked at.
func nth(all, short int) int {
	if testing.Short() {
		return short
	}
	return all
}

// proved: pogo finds a bug in each that hangs, and proves the others.
func proved(t *testing.T, cs []blockCase) {
	t.Helper()
	for _, c := range cs {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			want := Proven
			if c.hangs && !c.client {
				want = Bug
			}
			v := solve(t, program(t, c.src))
			if v.Kind == Limited && c.served { // there may be more requests
				v.Kind = Proven
			}
			if expect(t, v, want); c.client && len(v.Took()) == 0 {
				t.Error("doesn't say that the client has to go")
			}
		})
	}
}

// TestBlocksForReal: the table knows the answers.
func TestBlocksForReal(t *testing.T) {
	forReal(t, some(blockCases(), 31))
}

// forReal: each does what its case says, built and run.
func forReal(t *testing.T, cs []blockCase) {
	t.Helper()
	if testing.Short() {
		t.Skip("builds each program")
	}
	for _, c := range cs {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			dir := program(t, c.src)
			build := exec.CommandContext(t.Context(), "go", "build", "-o", "prog", ".")
			build.Dir = dir
			if out, err := build.CombinedOutput(); err != nil {
				t.Fatalf("%v\n%s\n%s", err, out, c.src)
			}
			bad := false
			for i := 0; i < 5 && !bad; i++ {
				hung, crashed := ran(t, filepath.Join(dir, "prog"), c.hangs, c.served)
				bad = hung || crashed
			}
			if bad != c.hangs && (bad || !c.rare) {
				t.Errorf("hangs or crashes: %v\n%s", bad, c.src)
			}
		})
	}
}
