package main

import (
	"context"
	"database/sql"
	"errors"
	"time"

	_ "modernc.org/sqlite"
)

const schema = `
create table if not exists payments(
	key text primary key, order_id text not null, amount integer not null,
	state text not null,      -- running or paid
	started integer not null, -- unix seconds
	receipt text not null default '');`

// claimTime is longer than a request to the provider may take: an older claim is of a server that died.
const claimTime = 30 * time.Second

type store struct {
	db *sql.DB
}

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

// claim says whether the caller is the one to make the payment: nobody has claimed it yet, or whoever did is dead.
func (s *store) claim(ctx context.Context, key string, p payment) (bool, error) {
	now := time.Now()
	res, err := s.db.ExecContext(ctx, `
		insert into payments (key, order_id, amount, state, started) values (?, ?, ?, 'running', ?)
		on conflict (key) do update set started = excluded.started where state = 'running' and started < ?`,
		key, p.Order, p.Amount, now.Unix(), now.Add(-claimTime).Unix())
	if err != nil {
		return false, err
	}
	n, err := res.RowsAffected()
	return n == 1, err
}

// receipt returns the receipt of a payment that is made.
func (s *store) receipt(ctx context.Context, key string) (receipt string, paid bool, err error) {
	err = s.db.QueryRowContext(ctx, `select receipt from payments where key = ? and state = 'paid'`, key).Scan(&receipt)
	if errors.Is(err, sql.ErrNoRows) {
		return "", false, nil
	}
	return receipt, err == nil, err
}

// finish saves that the payment is made.
func (s *store) finish(ctx context.Context, key, receipt string) error {
	_, err := s.db.ExecContext(ctx, `update payments set state = 'paid', receipt = ? where key = ?`, receipt, key)
	return err
}

// release gives up a claim, so that the next request can pay.
func (s *store) release(ctx context.Context, key string) error {
	_, err := s.db.ExecContext(ctx, `delete from payments where key = ? and state = 'running'`, key)
	return err
}
