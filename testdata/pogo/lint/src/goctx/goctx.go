package goctx

import "context"

func worker(ctx context.Context) { <-ctx.Done() }

func f(ctx context.Context) {
	go worker(ctx)
	go func() { <-ctx.Done() }()
	go func() {}() // want `goroutine without a context.Context`
}
