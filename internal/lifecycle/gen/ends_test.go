package gen

import (
	"fmt"
	"strings"
	"testing"
)

// looks are ways to find that neither of two goroutines, which close a and b as they end, has ended.
var looks = []struct {
	name, does string
	always     bool // it may look so even once both have
}{
	{"default", "select { case <-a: default: select { case <-b: default: <-never } }", false},
	{"func", "open := func(c chan int) bool { select { case <-c: return false; default: return true } }; if open(a) && open(b) { <-never }", false},
	{"list", "n := 0; for _, c := range []chan int{a, b} { select { case <-c: n++; default: } }; if n == 0 { <-never }", false},
	{"elsewhere", "hung := make(chan int); go func() { defer close(hung); select { case <-a: default: select { case <-b: default: <-never } } }(); <-hung", false},
	{"twice", "for range 2 { select { case <-a: return; default: } }; select { case <-b: default: <-never }", false},
	{"timer", "select { case <-a: case <-b: case <-time.After(time.Millisecond): <-never }", true},
	{"other", "c := make(chan int, 1); select { case <-a: case <-b: case c <- 1: <-never }", true},
}

// closers are ways to end with a close of a channel, C.
var closers = []struct{ name, does string }{
	{"close", "go func() { defer close(C); <-ctx.Done() }()"},
	{"last", "go func() { <-ctx.Done(); close(C) }()"},
	{"named", "go work(ctx, C)"},
	{"method", "go (&hub{done: C}).run(ctx)"},
	{"group", "{ var wg sync.WaitGroup; wg.Add(1); go func() { defer wg.Done(); <-ctx.Done() }(); go func() { defer close(C); wg.Wait() }() }"},
	{"nested", "go func() { defer close(C); c := make(chan int); go func() { defer close(c); <-ctx.Done() }(); <-c }()"},
}

const endProgram = `package main

import ("context"; "os/signal"; "sync"; "syscall"; "time")

var _ sync.Mutex
var _ = time.Now
var never = make(chan int)

type hub struct { done chan int }

func (h *hub) run(ctx context.Context) { defer close(h.done); <-ctx.Done() }
func work(ctx context.Context, done chan int) { defer close(done); <-ctx.Done() }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	a, b := make(chan int), make(chan int)
	%s
	%s
	%s
	%s
	<-ctx.Done()
}
`

// TestEnds: a goroutine that is left out ends at once in the model, but one that looks for it without waiting may come before.
func TestEnds(t *testing.T) {
	for i, l := range looks {
		for j, e := range closers {
			if testing.Short() && (i+j)%4 != 0 {
				continue
			}
			for _, tc := range []struct{ name, wait, want string }{{"bad", "", Bug}, {"ok", "<-a; <-b", Proven}} {
				if tc.want == Proven && l.always {
					continue
				}
				t.Run(l.name+"/"+e.name+"/"+tc.name, func(t *testing.T) {
					t.Parallel()
					of := func(c string) string { return strings.ReplaceAll(e.does, "C", c) }
					if v := solve(t, program(t, fmt.Sprintf(endProgram, of("a"), of("b"), tc.wait, l.does))); v.Kind != tc.want {
						t.Errorf("%s, not %s: %s", v.Kind, tc.want, v.Why)
					}
				})
			}
		}
	}
}
