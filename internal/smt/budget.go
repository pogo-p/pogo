package smt

import (
	"context"
	"fmt"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"
)

// MinSolverMemory is what a Budget counts each solver at until one has taken more: cvc5 starts small and grows,
// so counting what solvers hold at start would let too many in.
const MinSolverMemory = 256 << 20

// Budget bounds the memory of a run's solvers: none starts while those running, each counted at the most any solver
// has taken (MinSolverMemory at least), would pass mem bytes. cvc5 takes up to GBs a process, so a count of solvers
// doesn't keep a run in memory.
type Budget struct {
	mem uint64

	mu      sync.Mutex
	running uint64
	peak    uint64        // most memory any solver has taken
	held    bool          // a solver waited
	freed   chan struct{} // closed, and replaced, when a place frees
}

// NewBudget is a Budget of mem bytes; nil, which has room for every solver, when mem is 0.
func NewBudget(mem uint64) *Budget {
	if mem == 0 {
		return nil
	}
	return &Budget{mem: mem, freed: make(chan struct{})}
}

// Held says why solvers waited for memory, or "" if none did.
func (b *Budget) Held() string {
	if b == nil {
		return ""
	}
	b.mu.Lock()
	defer b.mu.Unlock()
	if !b.held {
		return ""
	}
	return fmt.Sprintf("solvers waited for memory: %d MB lets %d run at once, each counted at the %d MB the largest took",
		b.mem>>20, max(1, b.mem/b.each()), b.each()>>20)
}

func (b *Budget) each() uint64 { return max(b.peak, MinSolverMemory) }

// fits says one more solver fits beside those running; the first always does.
func (b *Budget) fits() bool { return b.running == 0 || (b.running+1)*b.each() <= b.mem }

func (b *Budget) raise(n uint64) {
	b.mu.Lock()
	b.peak = max(b.peak, n)
	b.mu.Unlock()
}

// place is a solver's share of a Budget, from acquire until free.
type place struct {
	b      *Budget
	done   chan struct{}
	once   sync.Once
	unhook func() bool // drops the release registered on the solver's context
}

// acquire waits until a solver fits, or ctx ends.
func (b *Budget) acquire(ctx context.Context) (*place, error) {
	if b == nil {
		return &place{}, nil
	}
	for {
		b.mu.Lock()
		if b.fits() {
			b.running++
			b.mu.Unlock()
			pl := &place{b: b, done: make(chan struct{})}
			// The solver dies with ctx, Closed or not. Not free: it may run before unhook is set.
			pl.unhook = context.AfterFunc(ctx, pl.release)
			return pl, nil
		}
		b.held = true
		freed := b.freed
		b.mu.Unlock()
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-freed:
		}
	}
}

// watch samples the memory of the solver at pid toward the Budget's peak while it runs: one that runs long can grow
// past what any finished solver took.
func (pl *place) watch(pid int) {
	if pl.b == nil {
		return
	}
	go func() {
		t := time.NewTicker(100 * time.Millisecond)
		defer t.Stop()
		for {
			select {
			case <-pl.done:
				return
			case <-t.C:
				pl.b.raise(rss(pid))
			}
		}
	}()
}

// free gives the place back. A solver's own peak isn't read on exit: Linux counts the parent's memory at fork in it.
func (pl *place) free() {
	if pl.b == nil {
		return
	}
	pl.unhook()
	pl.release()
}

func (pl *place) release() {
	pl.once.Do(func() {
		close(pl.done)
		b := pl.b
		b.mu.Lock()
		defer b.mu.Unlock()
		b.running--
		close(b.freed)
		b.freed = make(chan struct{})
	})
}

// rss is the resident memory of process pid in bytes (0 when unknown: not Linux, or gone).
func rss(pid int) uint64 {
	f, err := os.ReadFile("/proc/" + strconv.Itoa(pid) + "/statm")
	if err != nil {
		return 0
	}
	fs := strings.Fields(string(f))
	if len(fs) < 2 {
		return 0
	}
	pages, _ := strconv.ParseUint(fs[1], 10, 64)
	return pages * uint64(os.Getpagesize()) //nolint:gosec // page size is positive
}

// budgetKey carries a context's Budget.
type budgetKey struct{}

// WithBudget starts every solver under ctx within b.
func WithBudget(ctx context.Context, b *Budget) context.Context {
	return context.WithValue(ctx, budgetKey{}, b)
}

// Riding starts solvers under ctx outside its Budget, on their caller's place: a caller holding a solver can't wait
// for a second, or callers holding every place would wait on each other.
func Riding(ctx context.Context) context.Context {
	return context.WithValue(ctx, budgetKey{}, (*Budget)(nil))
}

func budgetOf(ctx context.Context) *Budget { b, _ := ctx.Value(budgetKey{}).(*Budget); return b }
