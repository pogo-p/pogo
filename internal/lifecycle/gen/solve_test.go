package gen

import "testing"

// TestSettles: a goroutine that only the data of all parts together brings into the model gets a part of its own, once.
func TestSettles(t *testing.T) {
	v := verdict(t, loaded(t, program(t, settles)), 2)
	if v.Kind != Bug || v.Rounds > 50 { // Done without an Add
		t.Errorf("%s after %d rounds: %s", v.Kind, v.Rounds, v.Why)
	}
}

const settles = `
package main

import (
	"context"
	"math/rand/v2"
	"os/signal"
	"sync"
	"syscall"
	"time"
)

type keeper struct {
	mu   sync.Mutex
	stop context.CancelFunc
	done bool
	c    chan int
}

func (k *keeper) set(c chan int) {
	k.mu.Lock()
	defer k.mu.Unlock()
	k.c = c
}

func (k *keeper) isDone() bool {
	k.mu.Lock()
	defer k.mu.Unlock()
	return k.done
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	sub, cancel := context.WithCancel(ctx)
	defer cancel()
	var (
		wg   sync.WaitGroup
		mu   sync.Mutex
		once sync.Once
	)
	a := make(chan int, 2)
	k := &keeper{stop: func() {}}
	k.c = make(chan int, 1)
	go func() {
		defer wg.Done()
		for !k.isDone() {
			time.Sleep(time.Millisecond)
		}
	}()
	go func() {
		k.mu.Lock()
		k.stop()
		k.mu.Unlock()
	}()
	k.set(make(chan int, 1))
	fs := []func(){func() {
		if ctx.Err() != nil {
			return
		}
	}}
	if rand.IntN(2) == 0 {
		fs = append(fs, func() {
			once.Do(func() {
				if mu.TryLock() {
					cancel()
					mu.Unlock()
				}
			})
		})
	} else {
		fs = append(fs, func() { k.mu.Lock(); k.done = true; k.mu.Unlock() })
	}
	for _, f := range fs {
		wg.Go(f)
	}
	select {
	case a <- 1:
	case <-sub.Done():
	}
}
`

// TestLoopOverFunc: how a loop over a function goes on is in the model from the start, so no round is spent on it.
func TestLoopOverFunc(t *testing.T) {
	for body, want := range map[string]string{
		"for v := range seq { use(v) }":                        Proven,
		"for v := range seq { if v > 1 { break } }":            Proven,
		"for v := range seq { if v > 1 { <-c } }":              Bug,
		"for v := range twice { if use(v); v > 0 { return } }": Bug,
	} {
		t.Run(body, func(t *testing.T) {
			t.Parallel()
			v := solve(t, program(t, "package main\n\nimport (\"os\"; \"os/signal\"; \"syscall\")\n\nvar c = make(chan int)\n\nfunc use(int) {}\n\n"+
				"func seq(yield func(int) bool) {\n\tfor i := range 4 {\n\t\tif !yield(i) {\n\t\t\treturn\n\t\t}\n\t}\n}\n\n"+
				"func twice(yield func(int) bool) { yield(1); yield(2) }\n\nfunc main() { signal.Notify(make(chan os.Signal, 1), syscall.SIGTERM); "+body+" }\n"))
			if expect(t, v, want); want == Proven && len(v.Parts[0].Kept) > 0 {
				t.Errorf("brought back: %q", v.Parts[0].Kept)
			}
		})
	}
}
