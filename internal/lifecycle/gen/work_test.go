package gen

import (
	"fmt"
	"testing"
)

const workProgram = `package main

import ("context"; "database/sql"; "os/signal"; "syscall"; "time")

var _ = time.Now
var db *sql.DB
var cond bool

func save(ctx context.Context) error { _, err := db.ExecContext(ctx, "insert"); return err }
func flusher(ctx context.Context) {
	t := time.NewTicker(time.Second)
	for { select { case <-ctx.Done(): _ = save(context.Background()); return; case <-t.C: _ = save(ctx) } }
}

type store interface { ExecContext(context.Context, string, ...any) (sql.Result, error) }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	cond = time.Now().IsZero()
	%s
}
`

// TestWorkers: main must not return while a goroutine still has a call outside to make that the stop doesn't end.
func TestWorkers(t *testing.T) {
	const none = "no work"
	for _, tc := range []struct{ name, want, src string }{
		{"the last write isn't waited for", Bug, `go flusher(ctx); <-ctx.Done()`},
		{"it is waited for", Proven, `done := make(chan struct{}); go func() { defer close(done); flusher(ctx) }(); <-ctx.Done(); <-done`},
		{"by a WaitGroup", Proven, `var wg sync.WaitGroup; wg.Go(func() { flusher(ctx) }); <-ctx.Done(); wg.Wait()`},
		{"two, both waited for", Proven, `var wg sync.WaitGroup; for range 2 { wg.Add(1); go func() { defer wg.Done(); flusher(ctx) }() }; <-ctx.Done(); wg.Wait()`},
		{"two, one waited for", Bug, `var wg sync.WaitGroup; wg.Go(func() { flusher(ctx) }); go flusher(ctx); <-ctx.Done(); wg.Wait()`},
		{"through another goroutine", Proven, `var wg sync.WaitGroup; wg.Go(func() { flusher(ctx) }); done := make(chan struct{}); go func() { wg.Wait(); close(done) }(); <-ctx.Done(); <-done`},
		{"one after the other", Proven, `a, b := make(chan struct{}), make(chan struct{}); go func() { defer close(a); flusher(ctx) }(); go func() { defer close(b); <-a }(); <-ctx.Done(); <-b`},
		{"not on one way out", Bug, `done := make(chan struct{}); go func() { defer close(done); flusher(ctx) }(); if cond { return }; <-ctx.Done(); <-done`},
		{"not if it is still at it", Bug, `done := make(chan struct{}); go func() { defer close(done); flusher(ctx) }(); <-ctx.Done(); select { case <-done: default: }`},
		{"only up to a timeout", Bug, `done := make(chan struct{}); go func() { defer close(done); flusher(ctx) }(); <-ctx.Done(); select { case <-done: case <-time.After(time.Second): }`},
		{"the write has a timeout", Bug, `go func() { <-ctx.Done(); c, cancel := context.WithTimeout(context.WithoutCancel(ctx), time.Second); defer cancel(); _ = save(c) }(); <-ctx.Done()`},
		{"a request", Bug, `go func() { <-ctx.Done(); r, _ := http.NewRequest("POST", "http://x", nil); _, _ = http.DefaultClient.Do(r) }(); <-ctx.Done()`},
		{"a request with a limit", Bug, `go func() { <-ctx.Done(); r, _ := http.NewRequest("POST", "http://x", nil); _, _ = (&http.Client{Timeout: time.Second}).Do(r) }(); <-ctx.Done()`},
		{"a request the stop ends", Proven, `go func() { r, _ := http.NewRequestWithContext(ctx, "POST", "http://x", nil); _, _ = http.DefaultClient.Do(r) }(); <-ctx.Done()`},
		{"a write whose ctx may be either", Bug, `c := ctx; if cond { c = context.Background() }; go func() { <-ctx.Done(); _ = save(c) }(); <-ctx.Done()`},
		{"a write main cancels", Proven, `c, cancel := context.WithCancel(context.Background()); defer cancel(); go func() { for c.Err() == nil { _ = save(c); time.Sleep(time.Second) } }(); <-ctx.Done()`},
		{"a write nobody cancels", Bug, `c, cancel := context.WithCancel(context.Background()); _ = cancel; go func() { for c.Err() == nil { _ = save(c); time.Sleep(time.Second) } }(); <-ctx.Done()`},
		{"a lock before the write", Bug, `var mu sync.Mutex; go func() { for { mu.Lock(); time.Sleep(time.Second); mu.Unlock() } }(); go func() { <-ctx.Done(); mu.Lock(); defer mu.Unlock(); _ = save(context.Background()) }(); <-ctx.Done()`},
		{"lets main go, then writes", Bug, `d := make(chan int); go func() { <-ctx.Done(); close(d); _ = save(context.Background()) }(); <-d`},
		{"counts itself done, then writes", Bug, `var wg sync.WaitGroup; wg.Add(1); go func() { <-ctx.Done(); wg.Done(); _ = save(context.Background()) }(); wg.Wait()`},
		{"writes once more after it lets main go", Bug, `d := make(chan int); go func() { <-ctx.Done(); _ = save(context.Background()); close(d); _ = save(context.Background()) }(); <-d`},
		{"writes at once", Bug, `go func() { _ = save(context.Background()) }(); <-ctx.Done()`},
		{"writes as it ends", Bug, `go func() { defer db.ExecContext(context.Background(), "insert"); <-ctx.Done() }(); <-ctx.Done()`},
		{"sleeps, then writes", Bug, `go func() { for ctx.Err() == nil { time.Sleep(time.Second); _ = save(context.Background()) } }(); <-ctx.Done()`},
		{"a place among a few, then writes", Bug, `s := make(chan int, 1); go func() { for { select { case s <- 1: case <-ctx.Done(): return }; _ = save(context.Background()); <-s } }(); <-ctx.Done()`},
		{"calls that take no ctx", Bug, `go func() { <-ctx.Done(); _, _ = http.Get("http://x") }(); <-ctx.Done()`},
		{"a write without a ctx", Bug, `go func() { <-ctx.Done(); _, _ = db.Exec("insert") }(); <-ctx.Done()`},
		{"through the program's own interface", Bug, `var s store = db; go func() { <-ctx.Done(); _, _ = s.ExecContext(context.Background(), "insert") }(); <-ctx.Done()`},
		{"what a worker is sent", Bug, `in := make(chan int); go func() { for range in { _ = save(context.Background()) } }(); for ctx.Err() == nil { in <- 1 }`},
		{"a worker told that there is no more", Proven, `in, done := make(chan int), make(chan int); go func() { defer close(done); for range in { _ = save(context.Background()) } }(); for ctx.Err() == nil { in <- 1 }; close(in); <-done`},
		{"a channel nobody sends on", Proven, `in := make(chan int); go func() { select { case <-ctx.Done(): case <-in: _ = save(context.Background()) } }(); <-ctx.Done()`},
		{"the stop ends its writes too", Proven, `go func() { for ctx.Err() == nil { _ = save(ctx); time.Sleep(time.Second) } }(); <-ctx.Done()`},
		{"a helper that only closes a channel", none, `c := make(chan int); go func() { <-ctx.Done(); close(c) }(); <-ctx.Done()`},
		{"main's own", none, `<-ctx.Done(); _ = save(context.Background())`},
		{"meant to be left", none, "\n//pogo:left the next start writes it again\ngo flusher(ctx)\n<-ctx.Done()"},
		{"one of two meant to be left", Bug, "\n//pogo:left the next start writes it again\ngo flusher(ctx)\ngo flusher(ctx)\n<-ctx.Done()"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			v := verdict(t, loaded(t, program(t, importing(fmt.Sprintf(workProgram, tc.src), "net/http", "sync"))).Workers(), 1)
			got := v.Kind
			if v.None {
				got = none
			}
			if got != tc.want {
				t.Errorf("%s, not %s: %s\n%s", got, tc.want, v.Why, v.Trace)
			}
		})
	}
}
