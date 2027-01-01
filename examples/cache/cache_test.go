package cache

import (
	"context"
	"testing"
	"testing/synctest"
)

// TestInvalidate: a change shows once the key is invalidated, and not before.
func TestInvalidate(t *testing.T) {
	row, loads := 1, 0
	c := New(func(context.Context, string) (int, error) { loads++; return row, nil })
	get := func(want int) {
		t.Helper()
		if got, err := c.Get(t.Context(), "k"); err != nil || got != want {
			t.Fatalf("got %d, %v, want %d", got, err, want)
		}
	}
	get(1)
	row = 2
	get(1)
	c.Invalidate("k")
	get(2)
	if loads != 2 {
		t.Fatalf("%d loads", loads)
	}
}

// TestInvalidateDuringLoad: a load that began before Invalidate neither answers a later Get nor fills the cache.
func TestInvalidateDuringLoad(t *testing.T) {
	synctest.Test(t, func(t *testing.T) { // fails at once if a Get waits for good
		goOn := make(chan struct{})
		loads := 0
		c := New(func(context.Context, string) (int, error) {
			loads++
			if loads == 1 {
				<-goOn
				return 1, nil // read before the change
			}
			return 2, nil
		})
		get := func() {
			t.Helper()
			if v, err := c.Get(t.Context(), "k"); err != nil || v != 2 {
				t.Fatalf("%d, %v", v, err)
			}
		}
		go func() { _, _ = c.Get(t.Context(), "k") }()
		synctest.Wait()
		c.Invalidate("k")
		get()
		close(goOn)
		synctest.Wait()
		get()
	})
}
