// Package metric is the part of OpenTelemetry's that the fixtures use.
package metric

import "context"

type Int64Counter interface {
	Add(ctx context.Context, incr int64)
}

type Float64Histogram interface {
	Record(ctx context.Context, incr float64)
}

type Meter interface {
	Collect(ctx context.Context) error
}
