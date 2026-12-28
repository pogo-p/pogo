package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"net/http"
)

var errDeclined = errors.New("card declined")

// pspClient calls the payment provider.
type pspClient struct {
	base string
	http *http.Client
}

// charge takes amount from card for order id; the id is the Idempotency-Key, so a retry never charges twice.
func (p *pspClient) charge(ctx context.Context, id, card string, amount int64) error {
	body, err := json.Marshal(map[string]any{"order_id": id, "card": card, "amount": amount})
	if err != nil {
		return err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, p.base+"/charges", bytes.NewReader(body))
	if err != nil {
		return err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("Idempotency-Key", id)
	resp, err := p.http.Do(req) //nolint:gosec // base is the configured provider
	if err != nil {
		return err
	}
	_ = resp.Body.Close()
	switch resp.StatusCode {
	case http.StatusOK:
		return nil
	case http.StatusPaymentRequired:
		return errDeclined
	default:
		return fmt.Errorf("charge %s: provider answered %d", id, resp.StatusCode)
	}
}
