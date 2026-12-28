package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"log/slog"
	"net"
	"net/http"
	"strconv"
	"sync"
	"time"
)

// broker is a fake queue: a producer adds a message every 200ms; /lease hands out messages for leaseTTL; /ack deletes
// one if its lease still holds. Every 4th ack applies but drops the connection before answering; every 7th answers
// 503 without applying.
type broker struct {
	leaseTTL time.Duration

	mu    sync.Mutex
	msgs  map[string]*message // by id; Lease empty when not leased
	order []string
	epoch string // per broker start, so ids never repeat across runs
	seq   int
	acks  int
}

func newBroker(leaseTTL time.Duration) *broker {
	return &broker{leaseTTL: leaseTTL, msgs: map[string]*message{},
		epoch: strconv.FormatInt(time.Now().Unix(), 36)}
}

// Serve answers on ln, and adds messages, until ctx is cancelled.
func (b *broker) Serve(ctx context.Context, ln net.Listener) error {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /lease", b.lease)
	mux.HandleFunc("POST /ack", b.ack)
	srv := &http.Server{Handler: mux, ReadHeaderTimeout: time.Second}
	go b.produce(ctx)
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

func (b *broker) produce(ctx context.Context) {
	t := time.NewTicker(200 * time.Millisecond)
	defer t.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-t.C:
		}
		b.mu.Lock()
		b.seq++
		id := fmt.Sprintf("%s-%06d", b.epoch, b.seq)
		body, _ := json.Marshal(map[string]any{"n": b.seq, "at": time.Now().UTC()})
		b.msgs[id] = &message{ID: id, Body: body}
		b.order = append(b.order, id)
		b.mu.Unlock()
	}
}

func (b *broker) lease(w http.ResponseWriter, r *http.Request) {
	limit, _ := strconv.Atoi(r.URL.Query().Get("max"))
	now := time.Now()
	b.mu.Lock()
	out := []message{}
	live := b.order[:0]
	for _, id := range b.order {
		m, ok := b.msgs[id]
		if !ok {
			continue // acked
		}
		live = append(live, id)
		if len(out) < limit && (m.Lease == "" || now.After(m.Deadline)) {
			m.Lease = strconv.FormatInt(now.UnixNano(), 36)
			m.Deadline = now.Add(b.leaseTTL)
			out = append(out, *m)
		}
	}
	b.order = live
	b.mu.Unlock()
	if err := json.NewEncoder(w).Encode(out); err != nil {
		slog.DebugContext(r.Context(), "lease response", "err", err)
	}
}

func (b *broker) ack(w http.ResponseWriter, r *http.Request) {
	var req struct{ ID, Lease string }
	if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
		http.Error(w, "bad request", http.StatusBadRequest)
		return
	}
	b.mu.Lock()
	b.acks++
	n := b.acks
	m, ok := b.msgs[req.ID]
	held := ok && m.Lease == req.Lease && time.Now().Before(m.Deadline)
	if held && n%7 != 0 {
		delete(b.msgs, req.ID)
	}
	b.mu.Unlock()
	switch {
	case !held:
		http.Error(w, "lease expired or reassigned", http.StatusConflict)
	case n%7 == 0:
		http.Error(w, "unavailable", http.StatusServiceUnavailable)
	case n%4 == 0:
		// Applied, but the client never hears so.
		conn, _, err := http.NewResponseController(w).Hijack()
		if err == nil {
			err = conn.Close()
		}
		if err != nil {
			slog.DebugContext(r.Context(), "dropped ack", "err", err)
		}
	default:
		w.WriteHeader(http.StatusNoContent)
	}
}
