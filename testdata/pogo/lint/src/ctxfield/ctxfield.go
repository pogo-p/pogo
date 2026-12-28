package ctxfield

import "context"

type holder struct {
	ctx context.Context // want `context.Context stored in a struct`
	n   int
}

type ok struct{ cancel context.CancelFunc }
