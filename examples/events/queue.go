package main

import (
	"context"
	"errors"
	"log/slog"
	"slices"
	"sync"
)

// Event is a change to an account.
type Event struct {
	Account string
	ID      int
	tries   int // times it was handed to a worker
}

const maxTries = 5

var errClosed = errors.New("the queue is closed")

// Queue hands events to its workers. Events of different accounts are handled at the same time, those of one account one after the
// other, in the order in which they were published. An event whose handler fails is handed out again, up to maxTries times.
type Queue struct {
	handle func(context.Context, Event) error

	mu      sync.Mutex
	changed *sync.Cond // waiting, busy or closed
	waiting []Event
	busy    map[string]bool // accounts that have an event at a worker
	closed  bool
}

// NewQueue makes a queue whose workers call handle.
func NewQueue(handle func(context.Context, Event) error) *Queue {
	q := &Queue{handle: handle, busy: map[string]bool{}}
	q.changed = sync.NewCond(&q.mu)
	return q
}

// Publish adds an event to the queue.
func (q *Queue) Publish(e Event) error {
	q.mu.Lock()
	defer q.mu.Unlock()
	if q.closed {
		return errClosed
	}
	q.waiting = append(q.waiting, e)
	q.changed.Broadcast()
	return nil
}

// Close takes no more events. Run returns once those in the queue are handled.
func (q *Queue) Close() {
	q.mu.Lock()
	defer q.mu.Unlock()
	q.closed = true
	q.changed.Broadcast()
}

// Run handles events with this many workers, until the queue is closed and empty.
func (q *Queue) Run(ctx context.Context, workers int) {
	var wg sync.WaitGroup
	for range workers {
		wg.Go(func() { q.work(ctx) })
	}
	wg.Wait()
}

func (q *Queue) work(ctx context.Context) {
	for {
		e, ok := q.next()
		if !ok {
			return
		}
		err := q.handle(ctx, e)
		if err != nil {
			q.retry(e, err) // before done: until then no worker takes the account's next event
		}
		q.done(e)
	}
}

// next waits for an event whose account isn't busy. It returns false once the queue is closed and empty.
func (q *Queue) next() (Event, bool) {
	q.mu.Lock()
	defer q.mu.Unlock()
	for {
		for i, e := range q.waiting {
			if !q.busy[e.Account] {
				q.waiting = slices.Delete(q.waiting, i, i+1)
				q.busy[e.Account] = true
				e.tries++
				return e, true
			}
		}
		if q.closed && len(q.waiting) == 0 {
			return Event{}, false
		}
		q.changed.Wait()
	}
}

// done makes way for the next event of e's account.
func (q *Queue) done(e Event) {
	q.mu.Lock()
	defer q.mu.Unlock()
	delete(q.busy, e.Account)
	q.changed.Broadcast()
}

// retry puts an event that failed back at the front of the queue.
func (q *Queue) retry(e Event, err error) {
	if e.tries == maxTries {
		slog.Error("event dropped", "account", e.Account, "id", e.ID, "err", err)
		return
	}
	q.mu.Lock()
	defer q.mu.Unlock()
	q.waiting = slices.Insert(q.waiting, 0, e)
	q.changed.Broadcast()
}
