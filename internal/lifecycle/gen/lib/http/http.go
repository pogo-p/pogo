// Package http is net/http, short. Its server: requests come any time, at most core.Requests in all or at once, and each goes to any handler.
package http

import (
	"context"
	"io"
	"net"
	real "net/http"
	"net/url"
	"time"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
)

type HandlerFunc func(real.ResponseWriter, *real.Request)

func (f HandlerFunc) ServeHTTP(w real.ResponseWriter, r *real.Request) { f(w, r) }

type ServeMux struct{ hs []real.Handler }

func NewServeMux() *ServeMux { return &ServeMux{} }

func (m *ServeMux) Handle(pattern string, h real.Handler) { m.hs = append(m.hs, h) }
func (m *ServeMux) HandleFunc(pattern string, f func(real.ResponseWriter, *real.Request)) {
	m.hs = append(m.hs, real.HandlerFunc(f))
}

// ServeHTTP: which handler fits, and whether one does, depends on the request.
func (m *ServeMux) ServeHTTP(w real.ResponseWriter, r *real.Request) {
	for _, h := range m.hs {
		if core.Maybe() {
			h.ServeHTTP(w, r)
			return
		}
	}
}

var std ServeMux

func Handle(pattern string, h real.Handler) { std.Handle(pattern, h) }
func HandleFunc(pattern string, f func(real.ResponseWriter, *real.Request)) {
	std.HandleFunc(pattern, f)
}

type Server struct {
	Handler real.Handler
	busy    int // connections with a request
	over    bool
	quit    chan struct{}
	hooks   []func()
}

func (s *Server) RegisterOnShutdown(f func()) { core.Yield(s); s.hooks = append(s.hooks, f) }

func (s *Server) begin() chan struct{} {
	if s.quit == nil {
		s.quit = make(chan struct{})
	}
	return s.quit
}

// serve starts a goroutine a request, until it is told to stop or listening fails.
func (s *Server) serve(broken chan struct{}) error {
	core.Yield(s)
	if s.over || core.Maybe() {
		if s.over {
			return real.ErrServerClosed
		}
		return failed
	}
	quit := s.begin()
	h := s.Handler
	if h == nil {
		h = &std
	}
	for range core.Requests() {
		go s.requests(h)
	}
	select {
	case <-quit:
		return real.ErrServerClosed
	case <-broken:
		return failed
	}
}

func (s *Server) Serve(l net.Listener) error {
	broken := make(chan struct{})
	go func() {
		for {
			if _, err := l.Accept(); err != nil {
				close(broken)
				return
			}
		}
	}()
	defer l.Close()
	return s.serve(broken)
}
func (s *Server) ServeTLS(l net.Listener, _, _ string) error { return s.Serve(l) }

func Serve(l net.Listener, h real.Handler) error {
	s := &Server{Handler: h}
	return s.Serve(l)
}

var failed error = &listenError{}

type listenError struct{ _ int }

func (*listenError) Error() string { return "" }

// requests is one request after another.
func (s *Server) requests(h real.Handler) {
	for {
		core.Yield(s)
		if s.over {
			return
		}
		s.busy++
		s.one(h)
		if !core.Raised() {
			core.Few()
			return
		}
	}
}

func (s *Server) one(h real.Handler) {
	ctx, cancel := context.WithCancel(context.Background())
	core.Arm(ctx.Done(), core.May) // the caller may go
	defer func() {
		cancel()
		_ = recover()
		core.Yield(s)
		s.busy--
	}()
	r := (&real.Request{}).WithContext(ctx)
	h.ServeHTTP(core.Some[real.ResponseWriter](), r)
}

func (s *Server) ListenAndServe() error               { return s.serve(nil) }
func (s *Server) ListenAndServeTLS(_, _ string) error { return s.serve(nil) }

func (s *Server) stop() {
	core.Yield(s)
	q := s.begin()
	if !s.over {
		s.over = true
		close(q)
	}
}

func (s *Server) Shutdown(ctx context.Context) error {
	s.stop()
	for _, f := range s.hooks {
		go f()
	}
	idle := make(chan struct{})
	go func() {
		core.Await(&s.busy)
		core.Cancel(idle)
	}()
	select {
	case <-idle:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}
func (s *Server) Close() error { s.stop(); return nil }

func ListenAndServe(addr string, h real.Handler) error {
	s := &Server{Handler: h}
	return s.serve(nil)
}

func ListenAndServeTLS(_, _, _ string, h real.Handler) error { return ListenAndServe("", h) }

func ServeTLS(l net.Listener, h real.Handler, _, _ string) error { return Serve(l, h) }

func (m *ServeMux) Handler(*real.Request) (real.Handler, string) {
	return real.HandlerFunc(m.ServeHTTP), ""
}

func CrossOriginProtection_Handler(_ *real.CrossOriginProtection, h real.Handler) real.Handler {
	return h
}

// MaxBytesReader: that it may end sooner than r is left out.
func MaxBytesReader(_ real.ResponseWriter, r io.ReadCloser, _ int64) io.ReadCloser { return r }

func StripPrefix(_ string, h real.Handler) real.Handler    { return h }
func AllowQuerySemicolons(h real.Handler) real.Handler     { return h }
func MaxBytesHandler(h real.Handler, _ int64) real.Handler { return h }

// TimeoutHandler: h goes on by itself when its time is up.
func TimeoutHandler(h real.Handler, _ time.Duration, _ string) real.Handler {
	return real.HandlerFunc(func(w real.ResponseWriter, r *real.Request) {
		ctx, cancel := context.WithTimeout(r.Context(), 1)
		defer cancel()
		done := make(chan struct{})
		go func() {
			defer close(done)
			h.ServeHTTP(w, r.WithContext(ctx))
		}()
		select {
		case <-done:
		case <-ctx.Done():
		}
	})
}

type Request struct{ ctx context.Context }

func (r *Request) Context() context.Context {
	if r.ctx == nil {
		return context.Background()
	}
	return r.ctx
}
func (r *Request) WithContext(ctx context.Context) *Request { return &Request{ctx: ctx} }

// Client asks outside: that takes any time, up to its limit if it has one or till the request's context ends.
type Client struct {
	Transport real.RoundTripper
	Timeout   time.Duration
}

func (c *Client) Do(r *Request) (*real.Response, error) {
	if c.outside() && c.Timeout <= 0 {
		Work(r)
		Wait(r)
		return c.answer(r)
	}
	return c.doInTime(r)
}

func (c *Client) outside() bool {
	_, ok := c.Transport.(*real.Transport)
	return ok || c.Transport == nil
}

// doInTime is Do where every client has a limit.
func (c *Client) doInTime(r *Request) (*real.Response, error) {
	if !c.outside() {
		ctx := r.Context()
		if c.Timeout > 0 {
			var cancel func()
			ctx, cancel = context.WithTimeout(ctx, 1)
			_ = cancel // it is till the body is closed
		}
		return c.Transport.RoundTrip((&real.Request{}).WithContext(ctx))
	}
	Work(r)
	return c.answer(r)
}

// Work is a request where it is asked whether main waits for it.
func Work(r *Request) {
	if r != nil {
		core.Work(r.Context().Done())
	}
}

func (*Client) answer(r *Request) (*real.Response, error) {
	if err := r.Context().Err(); err != nil {
		return nil, err
	}
	if core.Some[error]() != nil {
		return nil, noAnswer
	}
	return core.Some[*real.Response](), nil
}

// Wait is for an answer, which may never come. Without a request, as when making it failed, there is none.
func Wait(r *Request) {
	if r == nil || core.Comes() {
		return
	}
	if r.Context().Done() == nil {
		select {}
	}
	core.Answer(r.Context().Done())
}

var noAnswer error = &clientError{}

type clientError struct{ _ int }

func (*clientError) Error() string { return "" }

func (c *Client) get() (*real.Response, error) { return c.Do(&Request{}) }

func (c *Client) Get(string) (*real.Response, error)                      { return c.get() }
func (c *Client) Head(string) (*real.Response, error)                     { return c.get() }
func (c *Client) Post(_, _ string, _ io.Reader) (*real.Response, error)   { return c.get() }
func (c *Client) PostForm(_ string, _ url.Values) (*real.Response, error) { return c.get() }
func Get(string) (*real.Response, error)                                  { return real.DefaultClient.Get("") }
func Transport_RoundTrip(_ *real.Transport, r *Request) (*real.Response, error) {
	return (&Client{}).Do(r)
}
func Head(string) (*real.Response, error)                     { return real.DefaultClient.Get("") }
func Post(_, _ string, _ io.Reader) (*real.Response, error)   { return real.DefaultClient.Get("") }
func PostForm(_ string, _ url.Values) (*real.Response, error) { return real.DefaultClient.Get("") }

func NewRequest(_, _ string, _ io.Reader) (*Request, error) {
	return NewRequestWithContext(context.Background(), "", "", nil)
}

func NewRequestWithContext(ctx context.Context, _, _ string, _ io.Reader) (*Request, error) {
	if core.Maybe() {
		return nil, noAnswer
	}
	return &Request{ctx: ctx}, nil
}
