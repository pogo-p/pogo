// Command shop sells items over HTTP and takes payment through a payment provider that confirms each charge with a
// webhook back to the shop. Entry points: POST /orders, GET /orders/{id}, POST /webhooks/payments,
// POST /admin/restock, and a background reconciler that retries charges whose answer was lost.
// Authentication is left out on purpose: a real shop checks the webhook's signature and who may restock.
package main

import (
	"context"
	"errors"
	"flag"
	"log/slog"
	"net"
	"net/http"
	"os"
	"os/signal"
	"syscall"
	"time"
)

func main() {
	dbPath := flag.String("db", "shop.db", "SQLite file")
	addr := flag.String("addr", "127.0.0.1:18085", "listen address")
	pspURL := flag.String("psp", "http://127.0.0.1:18086", "payment provider URL")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	err := run(ctx, *dbPath, *addr, *pspURL)
	stop()
	if err != nil {
		slog.Error("shop", "err", err)
		os.Exit(1)
	}
}

// run opens the database, then serves and reconciles until ctx is cancelled; the database closes after both stop.
func run(ctx context.Context, dbPath, addr, pspURL string) (err error) {
	db, err := openDB(ctx, dbPath)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, db.Close()) }()
	ln, err := net.Listen("tcp", addr)
	if err != nil {
		return err
	}
	s := &shop{db: db, orderTimeout: 3 * time.Second,
		psp: &pspClient{base: pspURL, http: &http.Client{Transport: http.DefaultTransport}}}
	reconciled := make(chan error, 1)
	go func() { reconciled <- s.reconcile(ctx, 5*time.Second, 10*time.Second) }()
	err = s.Serve(ctx, ln)
	return errors.Join(err, <-reconciled)
}

// Serve answers on ln until ctx is cancelled, then gives in-flight requests 5s to finish.
func (s *shop) Serve(ctx context.Context, ln net.Listener) error {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /orders", s.createOrder)
	mux.HandleFunc("GET /orders/{id}", s.getOrder)
	mux.HandleFunc("POST /webhooks/payments", s.paymentWebhook)
	mux.HandleFunc("POST /admin/restock", s.restock)
	srv := &http.Server{
		Handler:           mux,
		ReadHeaderTimeout: 5 * time.Second,
		BaseContext:       func(net.Listener) context.Context { return context.WithoutCancel(ctx) },
	}
	stopped := make(chan error, 1)
	go func() {
		<-ctx.Done()
		sctx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
		defer cancel()
		err := srv.Shutdown(sctx)
		if errors.Is(err, context.DeadlineExceeded) {
			err = srv.Close()
		}
		stopped <- err
	}()
	if err := srv.Serve(ln); !errors.Is(err, http.ErrServerClosed) {
		return err
	}
	return <-stopped
}
