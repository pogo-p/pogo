// Package cache keeps values that are slow to load, such as rows of a database.
package cache

import (
	"context"
	"errors"
	"sync"
)

// Cache loads each value once and keeps it until it is invalidated. Its methods may be called from any goroutine.
type Cache[V any] struct {
	load func(ctx context.Context, key string) (V, error)

	mu      sync.Mutex
	values  map[string]V
	loading map[string]*call[V]
}

var errPanic = errors.New("cache: the load panicked")

// call is a load that is under way.
type call[V any] struct {
	done  chan struct{} // closed when value and err are set
	value V
	err   error
}

// New makes an empty cache that gets its values from load.
func New[V any](load func(ctx context.Context, key string) (V, error)) *Cache[V] {
	return &Cache[V]{load: load, values: map[string]V{}, loading: map[string]*call[V]{}}
}

// Get returns the value of key, and loads it first if the cache doesn't have it. Calls for the same key at the same time share one
// load. An error isn't kept: the next Get tries again.
func (c *Cache[V]) Get(ctx context.Context, key string) (V, error) {
	c.mu.Lock()
	if v, ok := c.values[key]; ok {
		c.mu.Unlock()
		return v, nil
	}
	if l, ok := c.loading[key]; ok {
		c.mu.Unlock()
		select {
		case <-l.done:
			return l.value, l.err
		case <-ctx.Done():
			var zero V
			return zero, ctx.Err()
		}
	}
	l := &call[V]{done: make(chan struct{}), err: errPanic}
	c.loading[key] = l
	c.mu.Unlock()
	defer c.loaded(key, l) // after a panic too, or those who wait would wait for good

	l.value, l.err = c.load(context.WithoutCancel(ctx), key) // others may wait for it too
	return l.value, l.err
}

// loaded keeps the value of a load that has ended, and wakes those who wait for it.
func (c *Cache[V]) loaded(key string, l *call[V]) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.loading[key] == l { // else the key was invalidated: the value may be old
		delete(c.loading, key)
		if l.err == nil {
			c.values[key] = l.value
		}
	}
	close(l.done)
}

// Invalidate forgets the value of key. Call it after a change to what load reads: every Get that starts after Invalidate has returned
// sees that change.
func (c *Cache[V]) Invalidate(key string) {
	c.mu.Lock()
	defer c.mu.Unlock()
	delete(c.values, key)
	delete(c.loading, key) // it may have read the old value: the next Get loads again
}
