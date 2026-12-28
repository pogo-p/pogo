package gen

import (
	"strings"
	"testing"
)

// enders are how ctx ends with the signal.
var enders = []struct{ name, src string }{
	{"context", "ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM); defer stop()"},
	{"two signals", "ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM); defer stop()"},
	{"channel", "sig := make(chan os.Signal, 1); signal.Notify(sig, syscall.SIGTERM); ctx, stop := context.WithCancel(context.Background()); go func() { <-sig; stop() }()"},
	{"child", "top, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM); defer stop(); ctx, cancel := context.WithCancel(top); defer cancel()"},
	{"deadline", "top, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM); defer stop(); ctx, cancel := context.WithTimeout(top, time.Hour); defer cancel()"},
	{"cause", "top, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM); defer stop(); ctx, cancel := context.WithCancelCause(context.Background()); context.AfterFunc(top, func() { cancel(os.ErrClosed) })"},
}

// joins are how main waits for the worker: WORK is what it does, TELL how main tells it to end.
var joins = []struct {
	name, src string
	limited   bool // main goes on without it
	first     bool // before TELL
	two       bool // workers
	after     bool // the worker says so in its last line, not deferred
}{
	{name: "Wait", src: "var wg sync.WaitGroup; wg.Go(func() { WORK }); <-ctx.Done(); TELL; wg.Wait()"},
	{name: "closed channel", src: "done := make(chan int); go func() { defer close(done); WORK }(); <-ctx.Done(); TELL; <-done"},
	{name: "result", src: "done := make(chan error); go func() { func() { WORK }(); done <- nil }(); <-ctx.Done(); TELL; <-done", after: true},
	{name: "limit", src: "done := make(chan int); go func() { defer close(done); WORK }(); <-ctx.Done(); TELL; select { case <-done: case <-time.After(20 * time.Millisecond): }", limited: true},
	{name: "limit by a context", src: "done := make(chan int); go func() { defer close(done); WORK }(); <-ctx.Done(); TELL; with, free := context.WithTimeout(context.Background(), 20 * time.Millisecond); defer free(); select { case <-done: case <-with.Done(): }", limited: true},
	{name: "Wait elsewhere", src: "var wg sync.WaitGroup; wg.Go(func() { WORK }); done := make(chan int); go func() { wg.Wait(); close(done) }(); <-ctx.Done(); TELL; <-done"},
	{name: "deferred Wait", src: "var wg sync.WaitGroup; defer wg.Wait(); wg.Go(func() { WORK }); <-ctx.Done(); TELL"},
	{name: "Wait first", src: "var wg sync.WaitGroup; wg.Go(func() { WORK }); wg.Wait(); <-ctx.Done(); TELL", first: true},
	{name: "two workers", src: "var wg sync.WaitGroup; for range 2 { wg.Go(func() { WORK }) }; <-ctx.Done(); TELL; wg.Wait()", two: true},
}

// stoppers are what a worker does, and how it is told to end if not by ctx.
var stoppers = []struct {
	name, has, src, tell string
	ends                 bool
	one                  bool // only one worker is told
	dies                 bool // nothing after it is done, but what is deferred
}{
	{name: "ticks", src: "tick := time.NewTicker(time.Millisecond); defer tick.Stop(); for { select { case <-ctx.Done(): return; case <-tick.C: } }", ends: true},
	{name: "ranges over jobs", has: "jobs := make(chan int)", src: "for range jobs {}", tell: "close(jobs)", ends: true},
	{name: "waits for a value", has: "quit := make(chan int)", src: "<-quit", tell: "quit <- 1", ends: true, one: true},
	{name: "looks at a flag", has: "var quit atomic.Bool", src: "for !quit.Load() { time.Sleep(time.Millisecond) }", tell: "quit.Store(true)", ends: true},
	{name: "looks at Err", src: "for ctx.Err() == nil { time.Sleep(time.Millisecond) }", ends: true},
	{name: "sends or ends", has: "out := make(chan int)", src: "for { select { case out <- 1: case <-ctx.Done(): return } }", ends: true},
	{name: "sends to nobody", has: "out := make(chan int)", src: "for ctx.Err() == nil { out <- 1 }"},
	{name: "never looks", src: "for { time.Sleep(time.Millisecond) }"},
	{name: "breaks the select", src: "for { select { case <-ctx.Done(): break; case <-time.After(time.Millisecond): } }"},
	{name: "breaks the loop", src: "loop: for { select { case <-ctx.Done(): break loop; case <-time.After(time.Millisecond): } }", ends: true},
	{name: "looks and works", has: "var mu sync.Mutex; n := 0", src: "for { select { case <-ctx.Done(): return; default: }; mu.Lock(); n++; mu.Unlock(); time.Sleep(time.Millisecond) }", ends: true},
	{name: "drains", has: "jobs := make(chan int, 1); jobs <- 1", src: "for j := range jobs { if ctx.Err() != nil { continue }; _ = j }", tell: "close(jobs)", ends: true},
	{name: "waits for more", has: "quit := make(chan int)", src: "<-ctx.Done(); <-quit"},
	{name: "recovers", src: `defer func() { _ = recover() }(); <-ctx.Done(); panic("late")`, ends: true},
	{name: "Goexit", src: "<-ctx.Done(); runtime.Goexit()", ends: true, dies: true},
	{name: "has a helper", src: "in := make(chan int); go func() { defer close(in); <-ctx.Done() }(); <-in", ends: true},
	{name: "helper that sends", src: "in := make(chan int); go func() { <-ctx.Done(); in <- 1 }(); <-in; select { case <-in: case <-ctx.Done(): }", ends: true},
	{name: "helper kept waiting", src: "in := make(chan int); var wg sync.WaitGroup; wg.Go(func() { in <- 1 }); <-ctx.Done(); wg.Wait()"},
}

const stopProgram = `package main

func main() {
	ASKS
	HAS
	JOIN
}
`

func stopCases() (out []blockCase) {
	for _, a := range enders {
		for _, j := range joins {
			for _, s := range stoppers {
				src := strings.NewReplacer("ASKS", a.src, "HAS", s.has, "JOIN", j.src).Replace(stopProgram)
				src = strings.NewReplacer("WORK", s.src, "TELL", s.tell).Replace(src)
				hangs := !s.ends || j.first && s.tell != "" || j.two && s.one || j.after && s.dies
				out = append(out, blockCase{name: strings.Join([]string{a.name, j.name, s.name}, "/"), src: importing(src, tablePkgs...), hangs: hangs && !j.limited})
			}
		}
	}
	return out
}

// TestStops: however the end is asked for, main waits for the worker, whatever that does.
func TestStops(t *testing.T) {
	proved(t, some(stopCases(), nth(5, 47)))
}

// TestStopsForReal: the table knows the answers.
func TestStopsForReal(t *testing.T) {
	forReal(t, some(stopCases(), 31))
}
