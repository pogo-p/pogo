// Command fakepsp is a fake payment provider for the shop example: its own program, like a real provider, so pogo
// run on the shop never sees it.
package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"io"
	"log/slog"
	"net"
	"net/http"
	"os"
	"os/signal"
	"sync"
	"syscall"
	"time"
)

func main() {
	addr := flag.String("addr", "127.0.0.1:18086", "listen address")
	webhook := flag.String("webhook", "http://127.0.0.1:18085/webhooks/payments", "the shop's webhook URL")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	err := serve(ctx, *addr, *webhook)
	stop()
	if err != nil {
		slog.Error("fakepsp", "err", err)
		os.Exit(1)
	}
}

func serve(ctx context.Context, addr, webhook string) error {
	ln, err := net.Listen("tcp", addr)
	if err != nil {
		return err
	}
	return newFakePSP(webhook).Serve(ctx, ln)
}

// fakePSP is a fake payment provider. A charge is taken as the request arrives; the provider then delivers the
// "paid" webhook to the shop and waits for its answer (up to 30s) before answering the charge. Card "decline" gets
// 402. Card "drop" is charged but the connection closes with no answer; a retry with the same Idempotency-Key gets
// the first charge's result.
type fakePSP struct {
	webhook string
	hook    *http.Client
	mu      sync.Mutex
	charged map[string]bool // Idempotency-Key -> charged
}

func newFakePSP(webhook string) *fakePSP {
	return &fakePSP{webhook: webhook, hook: &http.Client{Transport: http.DefaultTransport}, charged: map[string]bool{}}
}

// Serve answers on ln until ctx is cancelled.
func (f *fakePSP) Serve(ctx context.Context, ln net.Listener) error {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /charges", f.charge)
	srv := &http.Server{Handler: mux, ReadHeaderTimeout: time.Second}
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

func (f *fakePSP) charge(w http.ResponseWriter, r *http.Request) {
	var c struct {
		OrderID string `json:"order_id"`
		Card    string `json:"card"`
		Amount  int64  `json:"amount"`
	}
	key := r.Header.Get("Idempotency-Key")
	if err := json.NewDecoder(io.LimitReader(r.Body, 1<<10)).Decode(&c); err != nil || key == "" {
		http.Error(w, "bad charge", http.StatusBadRequest)
		return
	}
	if c.Card == "decline" {
		http.Error(w, "declined", http.StatusPaymentRequired)
		return
	}
	f.mu.Lock()
	retry := f.charged[key]
	f.charged[key] = true
	f.mu.Unlock()
	if !retry {
		slog.InfoContext(r.Context(), "psp: charged", "order", c.OrderID, "amount", c.Amount)
		if c.Card == "drop" {
			if conn, _, err := http.NewResponseController(w).Hijack(); err == nil {
				_ = conn.Close() // charged, but the answer is lost
			}
			return
		}
	}
	start := time.Now()
	err := f.notify(r.Context(), c.OrderID)
	slog.InfoContext(r.Context(), "psp: webhook", "order", c.OrderID, "took", time.Since(start).Round(time.Millisecond), "err", err)
	w.WriteHeader(http.StatusOK)
}

// notify delivers the "paid" webhook, apart from the charge request's own lifetime, and waits for the shop's answer.
func (f *fakePSP) notify(ctx context.Context, order string) error {
	ctx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 30*time.Second)
	defer cancel()
	body, err := json.Marshal(map[string]string{"order_id": order, "status": "paid"})
	if err != nil {
		return err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, f.webhook, bytes.NewReader(body))
	if err != nil {
		return err
	}
	resp, err := f.hook.Do(req) //nolint:gosec // the shop's own webhook URL
	if err != nil {
		return err
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusNoContent {
		return errors.New("webhook answered " + resp.Status)
	}
	return nil
}
