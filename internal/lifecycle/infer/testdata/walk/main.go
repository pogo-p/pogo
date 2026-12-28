// Command walk is a fixture for infer's walk: two paths into one outside call (left from a goroutine, right
// directly), a mutex held across the call on one of them, and functions that never leave the process.
package main

import (
	"context"
	"net/http"
	"os"
	"os/signal"
	"sync"
)

type app struct {
	mu     sync.Mutex
	client *http.Client
	url    string
	n      int
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	a := &app{client: http.DefaultClient, url: "http://127.0.0.1:1"}
	done := make(chan struct{})
	go func() {
		a.left(ctx)
		close(done)
	}()
	a.right(ctx)
	<-done
	a.tidy()
}

// left posts with the mutex held.
func (a *app) left(ctx context.Context) {
	a.mu.Lock()
	a.post(ctx)
	a.mu.Unlock()
}

// right releases the mutex before it posts.
func (a *app) right(ctx context.Context) {
	a.mu.Lock()
	a.n++
	a.mu.Unlock()
	a.post(ctx)
}

func (a *app) post(ctx context.Context) {
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, a.url, nil)
	if err != nil {
		return
	}
	if resp, err := a.client.Do(req); err == nil {
		_ = resp.Body.Close()
	}
}

// tidy and count never leave the process.
func (a *app) tidy() {
	a.count()
	a.count()
}

func (a *app) count() int { return a.n }
