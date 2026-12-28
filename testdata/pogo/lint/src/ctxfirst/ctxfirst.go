package ctxfirst

import "context"

func good(ctx context.Context, n int) { _, _ = ctx, n }

func bad(n int, ctx context.Context) { _, _ = n, ctx } // want `context.Context must be the first parameter`

var lit = func(a, b int, ctx context.Context) {} // want `context.Context must be the first parameter`
