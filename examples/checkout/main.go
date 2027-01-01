// Command checkout takes payments. POST /payments charges the customer's card at a payment provider. A client that got no answer
// sends the same request again, with the same Idempotency-Key.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"log/slog"
	"net/http"
	"os"
	"os/signal"
	"syscall"
	"time"
)

func main() {
	dbPath := flag.String("db", "checkout.db", "SQLite file")
	addr := flag.String("addr", "127.0.0.1:18083", "listen address")
	providerURL := flag.String("provider", "http://127.0.0.1:18084", "the payment provider")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	err := run(ctx, *dbPath, *addr, *providerURL)
	stop()
	if err != nil {
		slog.Error("checkout", "err", err)
		os.Exit(1)
	}
}

// run serves until ctx is cancelled. Requests that are being answered get 15 s to finish.
func run(ctx context.Context, dbPath, addr, providerURL string) (err error) {
	st, err := openStore(ctx, dbPath)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, st.db.Close()) }()
	s := &server{store: st, provider: &provider{url: providerURL, client: &http.Client{Timeout: 10 * time.Second}}}
	srv := &http.Server{Addr: addr, Handler: s.routes(), ReadHeaderTimeout: 5 * time.Second}
	stopped := make(chan error, 1)
	go func() {
		<-ctx.Done()
		sctx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 15*time.Second)
		defer cancel()
		stopped <- srv.Shutdown(sctx)
	}()
	if err := srv.ListenAndServe(); !errors.Is(err, http.ErrServerClosed) {
		return err
	}
	return <-stopped
}

type server struct {
	store    *store
	provider *provider
}

func (s *server) routes() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /payments", s.pay)
	return mux
}

type payment struct {
	Order  string `json:"order"`
	Amount int64  `json:"amount"` // in cents
}

func (s *server) pay(w http.ResponseWriter, r *http.Request) {
	key := r.Header.Get("Idempotency-Key")
	var p payment
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<10)).Decode(&p); err != nil || key == "" || p.Amount <= 0 {
		http.Error(w, "bad request", http.StatusBadRequest)
		return
	}
	ctx := context.WithoutCancel(r.Context()) // a client that hangs up doesn't stop a payment half way

	claimed, err := s.store.claim(ctx, key, p)
	if err != nil {
		fail(w, key, err)
		return
	}
	if !claimed {
		receipt, paid, err := s.store.receipt(ctx, key)
		switch {
		case err != nil:
			fail(w, key, err)
		case paid:
			answer(w, receipt)
		default:
			http.Error(w, "this payment is being made, try again later", http.StatusConflict)
		}
		return
	}

	receipt, err := s.provider.charge(ctx, key, p)
	if err != nil {
		if err := s.store.release(ctx, key); err != nil {
			slog.ErrorContext(ctx, "release", "key", key, "err", err)
		}
		http.Error(w, "the payment failed, try again", http.StatusBadGateway)
		return
	}
	if err := s.store.finish(ctx, key, receipt); err != nil {
		fail(w, key, err)
		return
	}
	answer(w, receipt)
}

func answer(w http.ResponseWriter, receipt string) {
	w.Header().Set("Content-Type", "application/json")
	_ = json.NewEncoder(w).Encode(map[string]string{"receipt": receipt})
}

func fail(w http.ResponseWriter, key string, err error) {
	slog.Error("pay", "key", key, "err", err)
	http.Error(w, "internal error", http.StatusInternalServerError)
}
