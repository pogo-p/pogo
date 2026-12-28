// Command relay moves messages from a queue into SQLite: lease a batch, write each message in a transaction, ack it.
// The write is keyed by message id, so a redelivery (lost ack, expired lease, crash between commit and ack) lands
// once. Each message's work is bounded by its lease: past the deadline another consumer may hold it.
package main

import (
	"bytes"
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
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

// openStore opens the database and creates the table.
func openStore(ctx context.Context, path string) (*store, error) {
	db, err := sql.Open("sqlite", path+"?_pragma=busy_timeout(5000)&_pragma=journal_mode(WAL)")
	if err != nil {
		return nil, err
	}
	if _, err := db.ExecContext(ctx,
		`create table if not exists messages(id text primary key, body text not null, at text not null)`); err != nil {
		return nil, errors.Join(err, db.Close())
	}
	return &store{db: db}, nil
}

type message struct {
	ID       string          `json:"id"`
	Lease    string          `json:"lease"`
	Deadline time.Time       `json:"deadline"`
	Body     json.RawMessage `json:"body"`
}

// errLeaseLost: the broker gave the message to someone else; our write, if any, stands.
var errLeaseLost = errors.New("lease lost")

type relay struct {
	broker string
	store  *store
	client *http.Client
	margin time.Duration // stop working on a message this long before its lease ends
}

// Run relays until ctx is cancelled.
func (r *relay) Run(ctx context.Context) error {
	idle := time.NewTimer(0)
	defer idle.Stop()
	for {
		select {
		case <-ctx.Done():
			return nil
		case <-idle.C:
		}
		msgs, err := r.lease(ctx, 10)
		if err != nil {
			slog.WarnContext(ctx, "lease", "err", err)
		}
		for _, m := range msgs {
			// Stopping mid-batch leaves the rest leased; the broker redelivers them after their deadline.
			if ctx.Err() != nil {
				return nil
			}
			if err := r.handle(ctx, m); err != nil {
				slog.WarnContext(ctx, "message", "id", m.ID, "err", err)
			}
		}
		if len(msgs) == 0 {
			idle.Reset(500 * time.Millisecond)
		} else {
			idle.Reset(0)
		}
	}
}

func (r *relay) handle(ctx context.Context, m message) error {
	ctx, cancel := context.WithDeadline(ctx, m.Deadline.Add(-r.margin))
	defer cancel()
	if err := r.write(ctx, m); err != nil {
		return fmt.Errorf("write: %w", err) // not acked: redelivered after the lease
	}
	// The row is committed. Ack even if the lease deadline has passed: a lost or rejected ack only costs a
	// redelivery, which the primary key absorbs.
	actx, acancel := context.WithTimeout(context.WithoutCancel(ctx), 2*time.Second)
	defer acancel()
	//pogo:guard external the broker answers 409 to a repeated ack and changes nothing
	return r.ack(actx, m)
}

func (r *relay) write(ctx context.Context, m message) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	tx, err := r.store.db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()
	if _, err := tx.ExecContext(ctx, `insert into messages values (?, ?, ?) on conflict (id) do nothing`,
		m.ID, string(m.Body), time.Now().UTC().Format(time.RFC3339Nano)); err != nil {
		return err
	}
	// Committing after the lease ends would race the next consumer of this message.
	if err := ctx.Err(); err != nil {
		return err
	}
	return tx.Commit()
}

func (r *relay) lease(ctx context.Context, n int) ([]message, error) {
	ctx, cancel := context.WithTimeout(ctx, 2*time.Second)
	defer cancel()
	var msgs []message
	err := r.post(ctx, fmt.Sprintf("/lease?max=%d", n), nil, &msgs)
	return msgs, err
}

func (r *relay) ack(ctx context.Context, m message) error {
	return r.post(ctx, "/ack", map[string]string{"id": m.ID, "lease": m.Lease}, nil)
}

func (r *relay) post(ctx context.Context, path string, in, out any) error {
	var body io.Reader
	if in != nil {
		b, err := json.Marshal(in)
		if err != nil {
			return err
		}
		body = bytes.NewReader(b)
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, r.broker+path, body)
	if err != nil {
		return err
	}
	resp, err := r.client.Do(req)
	if err != nil {
		return err // includes a connection dropped before the response: the ack may or may not have applied
	}
	defer func() { _ = resp.Body.Close() }()
	switch {
	case resp.StatusCode == http.StatusConflict:
		return errLeaseLost
	case resp.StatusCode/100 != 2:
		return fmt.Errorf("broker status %d", resp.StatusCode)
	case out == nil:
		return nil
	}
	return json.NewDecoder(io.LimitReader(resp.Body, 1<<20)).Decode(out)
}

func main() {
	dbPath := flag.String("db", "relay.db", "SQLite file")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	err := run(ctx, *dbPath)
	stop()
	if err != nil {
		slog.Error("relay", "err", err)
		os.Exit(1)
	}
}

// run starts the store, then the fake broker, then the relay; on ctx's cancellation they stop in reverse: the
// relay first, then the broker, then the store.
func run(ctx context.Context, dbPath string) (err error) {
	st, err := openStore(ctx, dbPath)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, st.db.Close()) }()
	ln, err := net.Listen("tcp", "127.0.0.1:18082")
	if err != nil {
		return err
	}
	bctx, stopBroker := context.WithCancel(context.WithoutCancel(ctx)) // outlives ctx until the relay returns
	defer stopBroker()
	served := make(chan error, 1)
	go func() { served <- newBroker(3*time.Second).Serve(bctx, ln) }()
	r := &relay{broker: "http://" + ln.Addr().String(), store: st, margin: 500 * time.Millisecond,
		client: &http.Client{Transport: http.DefaultTransport}}
	err = r.Run(ctx)
	stopBroker()
	return errors.Join(err, <-served)
}
