package smt

import (
	"context"
	"testing"
	"time"
)

func TestBudget(t *testing.T) {
	ctx := context.Background()
	b := NewBudget(3 * MinSolverMemory)
	var held []*place
	for range 3 {
		pl, err := b.acquire(ctx)
		if err != nil {
			t.Fatal(err)
		}
		held = append(held, pl)
	}
	short, cancel := context.WithTimeout(ctx, 50*time.Millisecond)
	defer cancel()
	if _, err := b.acquire(short); err == nil {
		t.Fatal("a fourth solver fit in memory for three")
	}
	if b.Held() == "" {
		t.Error("no note that solvers waited for memory")
	}
	held[0].free()
	held[0].free() // twice: Close and the context's end both free
	if _, err := b.acquire(ctx); err != nil {
		t.Fatal(err)
	}
	b.mu.Lock()
	b.peak = 2 * MinSolverMemory // one solver grew: the rest count at its size
	ok := b.fits()
	b.mu.Unlock()
	if ok {
		t.Error("a solver fit beside 3 running at twice the floor in 3 floors")
	}
	ended, end := context.WithCancel(ctx)
	pl, err := NewBudget(MinSolverMemory).acquire(ended)
	if err != nil {
		t.Fatal(err)
	}
	end() // the solver dies with its context: its place frees without Close
	if _, err := pl.b.acquire(ctx); err != nil {
		t.Fatal(err)
	}
	for range 1000 { // ended already: the place frees while acquire is still making it
		pl, err := NewBudget(MinSolverMemory).acquire(ended)
		if err != nil {
			t.Fatal(err)
		}
		<-pl.done
	}
}
