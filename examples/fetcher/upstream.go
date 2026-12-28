package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"log/slog"
	"net"
	"net/http"
	"sync/atomic"
	"time"
)

// flaky is a fake quote service that cycles through the ways an upstream goes wrong.
type flaky struct {
	n atomic.Int64
}

var modes = []string{"ok", "500", "ok", "429", "truncated", "ok", "hang", "malformed", "stale", "404"}

// Serve answers on ln until ctx is cancelled.
func (f *flaky) Serve(ctx context.Context, ln net.Listener) error {
	h := func(w http.ResponseWriter, r *http.Request) {
		if err := f.serve(w, r); err != nil {
			slog.DebugContext(r.Context(), "fake upstream", "err", err)
		}
	}
	srv := &http.Server{Handler: http.HandlerFunc(h), ReadHeaderTimeout: time.Second}
	closed := make(chan error, 1)
	go func() {
		<-ctx.Done()
		closed <- srv.Close()
	}()
	if err := srv.Serve(ln); !errors.Is(err, http.ErrServerClosed) {
		return err
	}
	return <-closed
}

func (f *flaky) serve(w http.ResponseWriter, r *http.Request) error {
	q := quote{Symbol: "XYZ", Price: 101.25, AsOf: time.Now().UTC()}
	switch modes[int(f.n.Add(1)-1)%len(modes)] {
	case "ok":
		return json.NewEncoder(w).Encode(q)
	case "500":
		http.Error(w, "boom", http.StatusInternalServerError)
	case "429":
		w.Header().Set("Retry-After", "1")
		http.Error(w, "slow down", http.StatusTooManyRequests)
	case "404":
		http.NotFound(w, r)
	case "truncated":
		// Promise a full body, send part of it, drop the connection.
		conn, buf, err := http.NewResponseController(w).Hijack()
		if err != nil {
			return err
		}
		body, _ := json.Marshal(q)
		fmt.Fprintf(buf, "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n%s",
			len(body), body[:len(body)/2])
		return errors.Join(buf.Flush(), conn.Close())
	case "hang":
		<-r.Context().Done() // until the client gives up
	case "malformed":
		_, err := w.Write([]byte("<html>upstream proxy error</html>")) // a 200 that isn't JSON
		return err
	case "stale":
		q.AsOf = q.AsOf.Add(-time.Hour)
		return json.NewEncoder(w).Encode(q)
	}
	return nil
}
