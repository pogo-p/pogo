// Command fetcher polls an upstream quote service and publishes the last good quote to a file. Each attempt has its
// own deadline; transient failures (5xx, 429, truncated bodies, timeouts) are retried a bounded number of times,
// permanent ones (other 4xx, malformed or invalid quotes) end the round. Nothing is published once ctx is cancelled.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"log/slog"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"strconv"
	"syscall"
	"time"
)

type quote struct {
	Symbol string    `json:"symbol"`
	Price  float64   `json:"price"`
	AsOf   time.Time `json:"as_of"`
}

func (q quote) validate(now time.Time) error {
	switch {
	case q.Symbol == "":
		return errors.New("no symbol")
	case q.Price <= 0:
		return fmt.Errorf("price %v", q.Price)
	case now.Sub(q.AsOf) > time.Minute:
		return fmt.Errorf("stale quote from %s", q.AsOf)
	}
	return nil
}

// statusError is a non-200 response.
type statusError struct {
	code       int
	retryAfter time.Duration
}

func (e *statusError) Error() string { return "upstream status " + strconv.Itoa(e.code) }

// errPermanent marks a failure retrying won't fix.
var errPermanent = errors.New("permanent")

type fetcher struct {
	url        string
	out        string
	every      time.Duration
	attemptTTL time.Duration
	tries      int
	client     *http.Client
}

// Run polls until ctx is cancelled.
func (f *fetcher) Run(ctx context.Context) error {
	t := time.NewTicker(f.every)
	defer t.Stop()
	for {
		q, err := f.fetch(ctx)
		switch {
		case ctx.Err() != nil:
			return nil
		case err != nil:
			slog.WarnContext(ctx, "poll failed", "err", err)
		default:
			// A response that arrived as ctx was cancelled is dropped, not published.
			if ctx.Err() != nil {
				return nil
			}
			if err := publish(f.out, q); err != nil {
				return err
			}
		}
		select {
		case <-ctx.Done():
			return nil
		case <-t.C:
		}
	}
}

// fetch makes up to f.tries attempts, backing off between them, and returns the first valid quote.
func (f *fetcher) fetch(ctx context.Context) (quote, error) {
	var err error
	for i := range f.tries {
		var q quote
		q, err = f.attempt(ctx)
		if err == nil {
			return q, nil
		}
		if ctx.Err() != nil || errors.Is(err, errPermanent) {
			return quote{}, err
		}
		wait := time.Duration(100<<i)*time.Millisecond + rand.N(100*time.Millisecond) //nolint:gosec // jitter
		if se, ok := errors.AsType[*statusError](err); ok && se.retryAfter > wait {
			wait = min(se.retryAfter, 5*time.Second)
		}
		slog.InfoContext(ctx, "retrying", "attempt", i+1, "in", wait, "err", err)
		select {
		case <-ctx.Done():
			return quote{}, ctx.Err()
		case <-time.After(wait):
		}
	}
	return quote{}, err
}

func (f *fetcher) attempt(ctx context.Context) (quote, error) {
	ctx, cancel := context.WithTimeout(ctx, f.attemptTTL)
	defer cancel()
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, f.url, nil)
	if err != nil {
		return quote{}, fmt.Errorf("%w: %w", errPermanent, err)
	}
	resp, err := f.client.Do(req)
	if err != nil {
		return quote{}, err // dial, reset, attempt deadline: retryable
	}
	defer func() {
		// Drain a little so the connection can be reused, then close whatever is left.
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4<<10))
		_ = resp.Body.Close()
	}()
	if resp.StatusCode != http.StatusOK {
		se := &statusError{code: resp.StatusCode}
		if s, err := strconv.Atoi(resp.Header.Get("Retry-After")); err == nil {
			se.retryAfter = time.Duration(s) * time.Second
		}
		if resp.StatusCode == http.StatusTooManyRequests || resp.StatusCode >= 500 {
			return quote{}, se
		}
		return quote{}, fmt.Errorf("%w: %w", errPermanent, se)
	}
	var q quote
	dec := json.NewDecoder(io.LimitReader(resp.Body, 1<<20))
	if err := dec.Decode(&q); err != nil {
		if errors.Is(err, io.ErrUnexpectedEOF) || ctx.Err() != nil {
			return quote{}, fmt.Errorf("body cut short: %w", err) // connection dropped mid-body: retryable
		}
		return quote{}, fmt.Errorf("%w: decode: %w", errPermanent, err)
	}
	if err := q.validate(time.Now()); err != nil {
		return quote{}, fmt.Errorf("%w: %w", errPermanent, err)
	}
	return q, nil
}

// publish replaces path atomically, so readers never see a partial quote.
func publish(path string, q quote) (err error) {
	b, err := json.Marshal(q)
	if err != nil {
		return err
	}
	tmp, err := os.CreateTemp(filepath.Dir(path), ".quote-*")
	if err != nil {
		return err
	}
	defer func() {
		if err != nil {
			err = errors.Join(err, os.Remove(tmp.Name()))
		}
	}()
	if _, err = tmp.Write(b); err == nil {
		err = tmp.Sync()
	}
	if cerr := tmp.Close(); err == nil {
		err = cerr
	}
	if err != nil {
		return err
	}
	return os.Rename(tmp.Name(), path)
}

func main() {
	upstreamURL := flag.String("upstream", "", "quote URL; empty runs the fake flaky upstream")
	out := flag.String("out", "quote.json", "published quote")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	err := run(ctx, *upstreamURL, *out)
	stop()
	if err != nil {
		slog.Error("fetcher", "err", err)
		os.Exit(1)
	}
}

// run polls url until ctx is cancelled. With no url it serves the fake upstream first and stops it after the
// fetcher has returned, so no poll in flight loses its upstream.
func run(ctx context.Context, url, out string) error {
	f := &fetcher{url: url, out: out, every: 2 * time.Second, attemptTTL: time.Second, tries: 4,
		client: &http.Client{Transport: http.DefaultTransport}}
	if url != "" {
		return f.Run(ctx)
	}
	ln, err := net.Listen("tcp", "127.0.0.1:18081")
	if err != nil {
		return err
	}
	f.url = "http://" + ln.Addr().String() + "/quote"
	upCtx, stopUp := context.WithCancel(context.WithoutCancel(ctx)) // outlives ctx until the fetcher returns
	defer stopUp()
	served := make(chan error, 1)
	go func() { served <- (&flaky{}).Serve(upCtx, ln) }()
	err = f.Run(ctx)
	stopUp()
	return errors.Join(err, <-served)
}
