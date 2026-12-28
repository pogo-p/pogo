package main

import (
	"context"
	"crypto/rand"
	"database/sql"
	"encoding/json"
	"errors"
	"log/slog"
	"net/http"
	"time"
)

type shop struct {
	db           *sql.DB
	psp          *pspClient
	orderTimeout time.Duration
}

type order struct {
	ID     string `json:"id"`
	Item   string `json:"item"`
	Qty    int64  `json:"qty"`
	Amount int64  `json:"amount"`
	Status string `json:"status"`
	card   string
}

var errNoStock = errors.New("out of stock or unknown item")

func now() string { return time.Now().UTC().Format(time.RFC3339Nano) }

// createOrder reserves the stock, then takes the payment.
func (s *shop) createOrder(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Item string `json:"item"`
		Qty  int64  `json:"qty"`
		Card string `json:"card"`
	}
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<10)).Decode(&req); err != nil ||
		req.Qty <= 0 || req.Qty > 10 || req.Card == "" {
		http.Error(w, "bad order", http.StatusBadRequest)
		return
	}
	ctx, cancel := context.WithTimeout(r.Context(), s.orderTimeout)
	defer cancel()
	o, err := s.reserve(ctx, req.Item, req.Qty, req.Card)
	if err == nil {
		err = s.pay(ctx, &o)
	}
	switch {
	case err == nil:
		w.WriteHeader(http.StatusCreated)
		_ = json.NewEncoder(w).Encode(o)
	case errors.Is(err, errNoStock):
		http.Error(w, err.Error(), http.StatusConflict)
	case errors.Is(err, errDeclined):
		http.Error(w, err.Error(), http.StatusPaymentRequired)
	default:
		slog.WarnContext(ctx, "order", "id", o.ID, "err", err)
		http.Error(w, "order "+o.ID+" not confirmed: check GET /orders/"+o.ID, http.StatusServiceUnavailable)
	}
}

// reserve takes the stock and records the order as pending, in one transaction.
func (s *shop) reserve(ctx context.Context, item string, qty int64, card string) (order, error) {
	o := order{ID: rand.Text()[:12], Item: item, Qty: qty, Status: "pending", card: card}
	tx, err := s.db.BeginTx(ctx, nil)
	if err != nil {
		return o, err
	}
	defer func() { _ = tx.Rollback() }()
	var price int64
	if err := tx.QueryRowContext(ctx, `select price from stock where item = ?`, item).Scan(&price); err != nil {
		if errors.Is(err, sql.ErrNoRows) {
			return o, errNoStock
		}
		return o, err
	}
	res, err := tx.ExecContext(ctx, `update stock set n = n - ? where item = ? and n >= ?`, qty, item, qty)
	if err != nil {
		return o, err
	}
	if n, _ := res.RowsAffected(); n == 0 {
		return o, errNoStock
	}
	o.Amount = price * qty
	if _, err := tx.ExecContext(ctx, `insert into orders values (?, ?, ?, ?, ?, 'pending', ?)`,
		o.ID, item, qty, o.Amount, card, now()); err != nil {
		return o, err
	}
	return o, tx.Commit()
}

// pay charges the card and marks the order paid in one transaction, so no order is marked paid without its charge.
func (s *shop) pay(ctx context.Context, o *order) error {
	tx, err := s.db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()
	if err := s.psp.charge(ctx, o.ID, o.card, o.Amount); err != nil {
		return err
	}
	if _, err := tx.ExecContext(ctx, `update orders set status = 'paid', updated = ? where id = ?`, now(), o.ID); err != nil {
		return err
	}
	if err := tx.Commit(); err != nil {
		return err
	}
	o.Status = "paid"
	return nil
}

func (s *shop) getOrder(w http.ResponseWriter, r *http.Request) {
	var o order
	err := s.db.QueryRowContext(r.Context(), `select id, item, qty, amount, status from orders where id = ?`,
		r.PathValue("id")).Scan(&o.ID, &o.Item, &o.Qty, &o.Amount, &o.Status)
	switch {
	case errors.Is(err, sql.ErrNoRows):
		http.NotFound(w, r)
	case err != nil:
		http.Error(w, err.Error(), http.StatusServiceUnavailable)
	default:
		_ = json.NewEncoder(w).Encode(o)
	}
}

// paymentWebhook records the provider's confirmation of a charge.
func (s *shop) paymentWebhook(w http.ResponseWriter, r *http.Request) {
	var ev struct {
		OrderID string `json:"order_id"`
		Status  string `json:"status"` // paid | failed
	}
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<10)).Decode(&ev); err != nil ||
		ev.Status != "paid" && ev.Status != "failed" {
		http.Error(w, "bad event", http.StatusBadRequest)
		return
	}
	if _, err := s.db.ExecContext(r.Context(), `update orders set status = ?, updated = ? where id = ? and status = 'pending'`,
		ev.Status, now(), ev.OrderID); err != nil {
		http.Error(w, err.Error(), http.StatusServiceUnavailable)
		return
	}
	w.WriteHeader(http.StatusNoContent)
}

func (s *shop) restock(w http.ResponseWriter, r *http.Request) {
	var req struct {
		Item string `json:"item"`
		N    int64  `json:"n"`
	}
	if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<10)).Decode(&req); err != nil || req.N <= 0 {
		http.Error(w, "bad restock", http.StatusBadRequest)
		return
	}
	if _, err := s.db.ExecContext(r.Context(), `update stock set n = n + ? where item = ?`, req.N, req.Item); err != nil {
		http.Error(w, err.Error(), http.StatusServiceUnavailable)
		return
	}
	w.WriteHeader(http.StatusNoContent)
}

// reconcile retries, every interval, the charge of orders pending for longer than age: their first answer was lost.
func (s *shop) reconcile(ctx context.Context, interval, age time.Duration) error {
	t := time.NewTicker(interval)
	defer t.Stop()
	for {
		select {
		case <-ctx.Done():
			return nil
		case <-t.C:
		}
		stale, err := s.stale(ctx, age)
		if err != nil {
			slog.WarnContext(ctx, "reconcile", "err", err)
			continue
		}
		for i := range stale {
			if err := s.pay(ctx, &stale[i]); err != nil {
				slog.WarnContext(ctx, "reconcile", "id", stale[i].ID, "err", err)
			}
		}
	}
}

func (s *shop) stale(ctx context.Context, age time.Duration) ([]order, error) {
	rows, err := s.db.QueryContext(ctx, `select id, item, qty, amount, card from orders where status = 'pending' and updated < ?`,
		time.Now().Add(-age).UTC().Format(time.RFC3339Nano))
	if err != nil {
		return nil, err
	}
	defer func() { _ = rows.Close() }()
	var out []order
	for rows.Next() {
		var o order
		if err := rows.Scan(&o.ID, &o.Item, &o.Qty, &o.Amount, &o.card); err != nil {
			return nil, err
		}
		out = append(out, o)
	}
	return out, rows.Err()
}
