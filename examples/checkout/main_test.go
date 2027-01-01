package main

import (
	"fmt"
	"net/http"
	"net/http/httptest"
	"path/filepath"
	"strings"
	"testing"
)

// fakeProvider charges once for each key, and each time without one. It hangs up after the first lost charges, without an answer.
type fakeProvider struct {
	receipts map[string]string
	lost     int
}

func (f *fakeProvider) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	key := r.Header.Get("Idempotency-Key")
	if key == "" {
		key = fmt.Sprintf("no key %d", len(f.receipts))
	}
	if f.receipts[key] == "" {
		f.receipts[key] = fmt.Sprintf("r%d", len(f.receipts)+1)
	}
	if f.lost > 0 {
		f.lost--
		panic(http.ErrAbortHandler)
	}
	fmt.Fprintf(w, `{"receipt": %q}`, f.receipts[key])
}

// TestPayOnce: requests with the same key pay once, also when the provider's answer to the first one is lost.
func TestPayOnce(t *testing.T) {
	for lost := range 2 {
		f := &fakeProvider{receipts: map[string]string{}, lost: lost}
		psp := httptest.NewServer(f)
		defer psp.Close()
		st, err := openStore(t.Context(), filepath.Join(t.TempDir(), "test.db"))
		if err != nil {
			t.Fatal(err)
		}
		defer func() { _ = st.db.Close() }()
		s := &server{store: st, provider: &provider{url: psp.URL, client: psp.Client()}}
		for i := range 3 {
			r := httptest.NewRequest(http.MethodPost, "/payments", strings.NewReader(`{"order": "o1", "amount": 500}`))
			r.Header.Set("Idempotency-Key", "k1")
			w := httptest.NewRecorder()
			s.routes().ServeHTTP(w, r)
			want := http.StatusOK
			if i < lost {
				want = http.StatusBadGateway
			}
			if w.Code != want || want == http.StatusOK && !strings.Contains(w.Body.String(), "r1") {
				t.Fatalf("request %d, %d lost: %d %s", i, lost, w.Code, w.Body)
			}
		}
		if len(f.receipts) != 1 {
			t.Fatalf("%d charges", len(f.receipts))
		}
	}
}
