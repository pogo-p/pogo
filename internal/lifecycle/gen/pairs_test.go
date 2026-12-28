package gen

import (
	"fmt"
	"testing"
)

// shared are things of a type T that two goroutines have, at x in main and at r in each: the first hangs if it sees what
// the second does to it, mostly only for a moment.
var shared = []struct{ name, is, set, sees, does string }{
	{"buffer", "c chan int", "x.c = make(chan int, 1)", "select { case <-r.c: <-never; case <-ctx.Done(): }", "r.c <- 1; select { case <-r.c: default: }"},
	{"full", "c chan int", "x.c = make(chan int, 1)", "select { case r.c <- 1: default: <-never }", "select { case r.c <- 1: <-r.c; default: }"},
	{"meet", "c chan int", "x.c = make(chan int)", "select { case <-r.c: <-never; case <-ctx.Done(): }", "select { case r.c <- 1: case <-ctx.Done(): }"},
	{"close", "c chan int", "x.c = make(chan int)", "select { case <-r.c: <-never; case <-ctx.Done(): }", "close(r.c)"},
	{"atomic", "b atomic.Bool", "", "if r.b.Load() { <-never }", "r.b.Store(true); r.b.Store(false)"},
	{"count", "n atomic.Int32", "", "if r.n.Load() == 1 { <-never }", "r.n.Add(1); r.n.Add(-1)"},
	{"lock", "mu sync.Mutex; b bool", "", "r.mu.Lock(); b := r.b; r.mu.Unlock(); if b { <-never }", "r.mu.Lock(); r.b = true; r.mu.Unlock(); r.mu.Lock(); r.b = false; r.mu.Unlock()"},
	{"read", "mu sync.RWMutex; b bool", "", "r.mu.RLock(); b := r.b; r.mu.RUnlock(); if b { <-never }", "r.mu.Lock(); r.b = true; r.mu.Unlock(); r.mu.Lock(); r.b = false; r.mu.Unlock()"},
	{"try", "mu sync.Mutex", "", "if !r.mu.TryLock() { <-never }; r.mu.Unlock()", "r.mu.Lock(); r.mu.Unlock()"},
	{"pointer", "mu sync.Mutex; p *int", "", "r.mu.Lock(); p := r.p; r.mu.Unlock(); if p != nil { <-never }", "r.mu.Lock(); r.p = new(int); r.mu.Unlock(); r.mu.Lock(); r.p = nil; r.mu.Unlock()"},
	{"map", "mu sync.Mutex; m map[int]int", "x.m = map[int]int{}", "r.mu.Lock(); n := len(r.m); r.mu.Unlock(); if n > 0 { <-never }", "r.mu.Lock(); r.m[1] = 1; r.mu.Unlock(); r.mu.Lock(); delete(r.m, 1); r.mu.Unlock()"},
	{"list", "mu sync.Mutex; l []int", "", "r.mu.Lock(); n := len(r.l); r.mu.Unlock(); if n > 0 { <-never }", "r.mu.Lock(); r.l = append(r.l, 1); r.mu.Unlock(); r.mu.Lock(); r.l = r.l[:0]; r.mu.Unlock()"},
	{"func", "mu sync.Mutex; f func()", "x.f = func() {}", "r.mu.Lock(); f := r.f; r.mu.Unlock(); f()", "r.mu.Lock(); old := r.f; r.f = func() { <-never }; r.mu.Unlock(); r.mu.Lock(); r.f = old; r.mu.Unlock()"},
	{"new", "mu sync.Mutex; c chan int", "", "r.mu.Lock(); c := r.c; r.mu.Unlock(); if c != nil { <-c }", "r.mu.Lock(); r.c = make(chan int); r.mu.Unlock(); r.mu.Lock(); r.c = nil; r.mu.Unlock()"},
}

// places are where main has x, and how a goroutine comes to it.
var places = []struct{ name, has, at string }{
	{"captured", "x := new(T)", "x"},
	{"package", "x := &g", "&g"},
	{"packagePointer", "x := gp", "gp"},
	{"field", "h := &hub{}; x := &h.x", "&h.x"},
	{"list", "xs := []*T{new(T)}; x := xs[0]", "xs[0]"},
	{"map", `m := map[string]*T{"a": new(T)}; x := m["a"]`, `m["a"]`},
	{"result", "x := new(T); get := func() *T { return x }", "get()"},
	{"sent", "x := new(T); refs := make(chan *T, 2); refs <- x; refs <- x", "<-refs"},
	{"boxed", "x := new(T); var a any = x", "a.(*T)"},
}

const pairProgram = `package main

import ("context"; "os/signal"; "sync"; "sync/atomic"; "syscall")

var _ atomic.Bool

type T struct { %s }
type hub struct { n int; x T }

var g T
var gp = new(T)
var never = make(chan int)

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	var wg sync.WaitGroup
	%s
	_, _ = x, ctx
	%s
	wg.Add(2)
	go func() { defer wg.Done(); r := %s; %s }()
	go func() { defer wg.Done(); r := %s; %s }()
	wg.Wait()
}
`

// TestPairs: two goroutines that are each followed without the other still find out about each other.
func TestPairs(t *testing.T) {
	for i, s := range shared {
		for j, p := range places {
			if testing.Short() && (i+j)%5 != 0 {
				continue
			}
			t.Run(s.name+"/"+p.name, func(t *testing.T) {
				t.Parallel()
				one, two := s.sees, s.does
				if (i+j)%2 == 1 {
					one, two = two, one
				}
				dir := program(t, fmt.Sprintf(pairProgram, s.is, p.has, s.set, p.at, one, p.at, two))
				if v := solve(t, dir); v.Kind != Bug {
					t.Errorf("%s: %s", v.Kind, v.Why)
				}
			})
		}
	}
}
