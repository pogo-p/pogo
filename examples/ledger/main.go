// Command ledger serves POST /transfers and applies each transfer in one SQLite transaction bounded by the request's
// ctx. A client that retries with the same Idempotency-Key gets the first result back; the money moves once.
package main

import (
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"flag"
	"log/slog"
	"net"
	"net/http"
	"os"
	"os/signal"
	"syscall"
	"time"

	_ "modernc.org/sqlite"
)

type store struct {
	db *sql.DB
}

// openStore opens the database and creates the tables.
func openStore(ctx context.Context, path string) (*store, error) {
	db, err := sql.Open("sqlite", path+"?_pragma=busy_timeout(5000)&_pragma=journal_mode(WAL)")
	if err != nil {
		return nil, err
	}
	if _, err := db.ExecContext(ctx, schema); err != nil {
		return nil, errors.Join(err, db.Close())
	}
	return &store{db: db}, nil
}

const schema = `
create table if not exists accounts(id text primary key, balance integer not null check (balance >= 0));
create table if not exists transfers(
	key text primary key, src text not null, dst text not null, amount integer not null, at text not null);
insert or ignore into accounts values ('alice', 1000), ('bob', 1000);`

type api struct {
	addr         string
	store        *store
	writeTimeout time.Duration
}

// Run serves until ctx is cancelled, then shuts the server down: in-flight requests get 8s to finish.
func (a *api) Run(ctx context.Context) error {
	ln, err := net.Listen("tcp", a.addr)
	if err != nil {
		return err
	}
	mux := http.NewServeMux()
	mux.HandleFunc("POST /transfers", a.transfer)
	srv := &http.Server{
		Handler:           mux,
		ReadHeaderTimeout: 5 * time.Second,
		// Requests keep ctx's values but not its cancellation: in-flight transactions finish during Shutdown.
		BaseContext: func(net.Listener) context.Context { return context.WithoutCancel(ctx) },
	}
	stopped := make(chan error, 1)
	go func() {
		<-ctx.Done()
		sctx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 8*time.Second)
		defer cancel()
		err := srv.Shutdown(sctx)
		if errors.Is(err, context.DeadlineExceeded) {
			err = srv.Close() // drops the stragglers; their transactions roll back
		}
		stopped <- err
	}()
	if err := srv.Serve(ln); !errors.Is(err, http.ErrServerClosed) {
		return err
	}
	return <-stopped
}

type transferReq struct {
	Src    string `json:"src"`
	Dst    string `json:"dst"`
	Amount int64  `json:"amount"`
}

var (
	errInsufficient = errors.New("insufficient funds")
	errUnknown      = errors.New("unknown account")
)

func (a *api) transfer(w http.ResponseWriter, r *http.Request) {
	key := r.Header.Get("Idempotency-Key")
	var req transferReq
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<10)).Decode(&req); err != nil || key == "" ||
		req.Amount <= 0 || req.Src == req.Dst {
		http.Error(w, "bad request", http.StatusBadRequest)
		return
	}
	ctx, cancel := context.WithTimeout(r.Context(), a.writeTimeout)
	defer cancel()
	replay, err := a.apply(ctx, key, req)
	switch {
	case errors.Is(err, errInsufficient), errors.Is(err, errUnknown):
		http.Error(w, err.Error(), http.StatusUnprocessableEntity)
	case errors.Is(err, context.DeadlineExceeded), errors.Is(err, context.Canceled):
		// Rolled back, or the commit's outcome is unknown: the client retries with the same key.
		http.Error(w, "timed out, retry with the same Idempotency-Key", http.StatusServiceUnavailable)
	case err != nil:
		slog.ErrorContext(ctx, "transfer", "key", key, "err", err)
		http.Error(w, "internal error", http.StatusInternalServerError)
	case replay:
		w.WriteHeader(http.StatusOK)
	default:
		w.WriteHeader(http.StatusCreated)
	}
}

// apply moves the money once per key. replay is true when key was already applied.
func (a *api) apply(ctx context.Context, key string, req transferReq) (replay bool, err error) {
	// No transaction starts for a client that has gone or a deadline that has passed.
	if err := ctx.Err(); err != nil {
		return false, err
	}
	tx, err := a.store.db.BeginTx(ctx, nil) // cancelling ctx rolls tx back
	if err != nil {
		return false, err
	}
	defer func() { _ = tx.Rollback() }() // no-op after Commit

	res, err := tx.ExecContext(ctx, `insert into transfers values (?, ?, ?, ?, ?) on conflict (key) do nothing`,
		key, req.Src, req.Dst, req.Amount, time.Now().UTC().Format(time.RFC3339Nano))
	if err != nil {
		return false, err
	}
	if n, _ := res.RowsAffected(); n == 0 {
		return true, nil
	}
	res, err = tx.ExecContext(ctx, `update accounts set balance = balance - ? where id = ? and balance >= ?`,
		req.Amount, req.Src, req.Amount)
	if err != nil {
		return false, err
	}
	if n, _ := res.RowsAffected(); n == 0 {
		return false, errInsufficient
	}
	res, err = tx.ExecContext(ctx, `update accounts set balance = balance + ? where id = ?`, req.Amount, req.Dst)
	if err != nil {
		return false, err
	}
	if n, _ := res.RowsAffected(); n == 0 {
		return false, errUnknown
	}
	// Last check before the point of no return; Commit itself takes no ctx and may outrun the deadline.
	if err := ctx.Err(); err != nil {
		return false, err
	}
	return false, tx.Commit()
}

func main() {
	dbPath := flag.String("db", "ledger.db", "SQLite file")
	addr := flag.String("addr", "127.0.0.1:18080", "listen address")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	err := run(ctx, *dbPath, *addr)
	stop()
	if err != nil {
		slog.Error("ledger", "err", err)
		os.Exit(1)
	}
}

// run opens the store and serves until ctx is cancelled; the store closes only after the server has stopped.
func run(ctx context.Context, dbPath, addr string) (err error) {
	st, err := openStore(ctx, dbPath)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, st.db.Close()) }()
	return (&api{addr: addr, store: st, writeTimeout: 2 * time.Second}).Run(ctx)
}
