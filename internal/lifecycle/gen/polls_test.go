package gen

import (
	"fmt"
	"strings"
	"testing"
)

const pollProgram = `package main

import ("context"; "os/signal"; "sync"; "sync/atomic"; "syscall"; "time")

type state struct { mu sync.Mutex; rw sync.RWMutex; b atomic.Bool; n atomic.Int32; on bool; p *int; m map[int]int }

func (s *state) isOn() bool { s.mu.Lock(); defer s.mu.Unlock(); return s.on }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	s := &state{m: map[int]int{}}
	var wg sync.WaitGroup
	done := make(chan int)
	_, _, _ = s, done, &wg
	%s
}
`

// TestPolls: a goroutine asks again and again for what another one, maybe, changes. Main waits for it.
func TestPolls(t *testing.T) {
	flags := []struct{ name, is, set, same string }{ // set makes is true, and same leaves it false
		{"atomic", `s.b.Load()`, `s.b.Store(true)`, `s.b.Store(false)`},
		{"number", `s.n.Load() > 0`, `s.n.Add(1)`, `s.n.Add(-1)`},
		{"mutex", `s.isOn()`, `s.mu.Lock(); s.on = true; s.mu.Unlock()`, `s.mu.Lock(); s.on = false; s.mu.Unlock()`},
		{"rwmutex", `func() bool { s.rw.RLock(); defer s.rw.RUnlock(); return s.p != nil }()`, `s.rw.Lock(); s.p = new(int); s.rw.Unlock()`, `s.rw.Lock(); s.p = nil; s.rw.Unlock()`},
		{"map", `func() bool { s.mu.Lock(); defer s.mu.Unlock(); return len(s.m) > 0 }()`, `s.mu.Lock(); s.m[1] = 1; s.mu.Unlock()`, `s.mu.Lock(); delete(s.m, 1); s.mu.Unlock()`},
	}
	setters := []struct{ name, src string }{
		{"go", `go func() { SET }()`},
		{"group", `wg.Go(func() { SET })`},
		{"nested", `go func() { go func() { SET }() }()`},
		{"later", `go func() { <-ctx.Done(); SET }()`},
		{"timer", `time.AfterFunc(time.Millisecond, func() { SET })`},
	}
	waits := []struct{ name, src string }{
		{"group", `wg.Go(func() { POLL }); SETTER; wg.Wait(); <-ctx.Done()`},
		{"channel", `go func() { defer close(done); POLL }(); SETTER; <-done; <-ctx.Done()`},
		{"two", `for range 2 { wg.Add(1); go func() { defer wg.Done(); POLL }() }; SETTER; <-ctx.Done(); wg.Wait()`},
	}
	i := 0
	for _, f := range flags {
		for _, g := range setters {
			for _, w := range waits {
				for _, until := range []bool{true, false} {
					for _, sets := range []bool{true, false} {
						if i++; testing.Short() && i%7 != 0 {
							continue
						}
						poll, set, want := "for "+f.is+" { time.Sleep(time.Millisecond) }", f.same, Proven
						if until {
							poll = strings.Replace(poll, f.is, "!("+f.is+")", 1)
						}
						if sets {
							set = f.set
						}
						if until != sets {
							want = Bug
						}
						t.Run(fmt.Sprintf("%s/%s/%s/until=%t/sets=%t", f.name, g.name, w.name, until, sets), func(t *testing.T) {
							t.Parallel()
							src := strings.NewReplacer("SETTER", strings.Replace(g.src, "SET", set, 1), "POLL", poll).Replace(w.src)
							if v := solve(t, program(t, fmt.Sprintf(pollProgram, src))); v.Kind != want {
								t.Errorf("%s, not %s: %s", v.Kind, want, v.Why)
							}
						})
					}
				}
			}
		}
	}
}
