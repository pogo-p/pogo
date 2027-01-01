package main

import (
	"context"
	"errors"
	"slices"
	"sync"
	"testing"
)

// TestRetry: an event that fails is handled again, before the next one.
func TestRetry(t *testing.T) {
	var got []int
	failed := false
	q := NewQueue(func(_ context.Context, e Event) error {
		if e.ID == 1 && !failed {
			failed = true
			return errors.New("once")
		}
		got = append(got, e.ID)
		return nil
	})
	for id := range 3 {
		if err := q.Publish(Event{Account: "alice", ID: id}); err != nil {
			t.Fatal(err)
		}
	}
	q.Close()
	q.Run(t.Context(), 1)
	if !slices.Equal(got, []int{0, 1, 2}) {
		t.Fatal(got)
	}
}

// TestRetryOrder: with several workers too, an event that fails is handled again before the next one.
func TestRetryOrder(t *testing.T) {
	for range 2000 {
		var mu sync.Mutex
		var got []int
		q := NewQueue(func(_ context.Context, e Event) error {
			mu.Lock()
			defer mu.Unlock()
			if e.tries < 3 {
				return errors.New("not yet")
			}
			got = append(got, e.ID)
			return nil
		})
		for id := range 4 {
			_ = q.Publish(Event{Account: "alice", ID: id})
		}
		q.Close()
		q.Run(t.Context(), 4)
		if !slices.Equal(got, []int{0, 1, 2, 3}) {
			t.Fatal(got)
		}
	}
}
