package main

import (
	"context"
	"database/sql"
	"errors"

	_ "modernc.org/sqlite"
)

const schema = `
create table if not exists stock(item text primary key, n integer not null check (n >= 0), price integer not null);
create table if not exists orders(
	id text primary key, item text not null, qty integer not null, amount integer not null, card text not null,
	status text not null, updated text not null);
insert or ignore into stock values ('mug', 100, 1200), ('tee', 100, 2500);`

// openDB opens the shop's database. Transactions take SQLite's write lock at BEGIN (_txlock=immediate).
func openDB(ctx context.Context, path string) (*sql.DB, error) {
	db, err := sql.Open("sqlite", path+"?_txlock=immediate&_pragma=busy_timeout(5000)&_pragma=journal_mode(WAL)")
	if err != nil {
		return nil, err
	}
	// SQLite has one writer at a time: a single connection keeps writers from failing with SQLITE_BUSY.
	db.SetMaxOpenConns(1)
	if _, err := db.ExecContext(ctx, schema); err != nil {
		return nil, errors.Join(err, db.Close())
	}
	return db, nil
}
