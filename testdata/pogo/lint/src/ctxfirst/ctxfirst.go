package ctxfirst

import "context"

func good(ctx context.Context, n int) { _, _ = ctx, n }

func bad(n int, ctx context.Context) { _, _ = n, ctx } // want `context.Context must be the first parameter`

var lit = func(a, b int, ctx context.Context) {} // want `context.Context must be the first parameter`

type client struct{}

func (*client) get(ctx context.Context) error { return nil }

func read(ctx context.Context, f func(*client, context.Context) error) error { return f(nil, ctx) }

var _ = read(context.Background(), (*client).get)

func notAMethod(c *client, ctx context.Context) {} // want `context.Context must be the first parameter`

type callback func(n int, ctx context.Context) // want `context.Context must be the first parameter`

type third func(*client, int, context.Context) // want `context.Context must be the first parameter`
