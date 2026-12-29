package metrics

import (
	"context"

	"go.opentelemetry.io/otel/metric"
)

type counter struct{}

func (counter) Add(ctx context.Context, n int64) {}

func count(c metric.Int64Counter, h metric.Float64Histogram, m metric.Meter, own counter) {
	c.Add(context.Background(), 1)
	h.Record(context.TODO(), 0.5)
	m.Collect(context.Background())                                   // want `context.Background outside func main`
	own.Add(context.Background(), 1)                                  // want `context.Background outside func main`
	c.Add(context.WithValue(context.Background(), counter{}, "x"), 1) // want `context.Background outside func main`
}
