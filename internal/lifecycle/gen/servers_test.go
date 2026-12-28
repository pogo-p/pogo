package gen

import (
	"strings"
	"testing"
)

// answerers are what a request comes to: DO is what it does.
var answerers = []struct{ name, has, handler string }{
	{"func", "", "http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { DO })"},
	{"mux", `mux := http.NewServeMux(); mux.HandleFunc("GET /", func(w http.ResponseWriter, r *http.Request) { DO })`, "mux"},
	{"type", "", "&api{ctx: ctx, out: out}"},
	{"default mux", `http.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) { DO })`, "nil"},
	{"wrapped", "", "logged(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { DO }))"},
	{"method", "a := &api{ctx: ctx, out: out}; mux := http.NewServeMux(); mux.Handle(\"/\", http.HandlerFunc(a.ServeHTTP))", "mux"},
}

// doings are what the handler does.
var doings = []struct {
	name, src string
	ends      bool
	client    bool // only the client ends it
}{
	{"answers", "w.WriteHeader(204)", true, false},
	{"waits for ctx", "<-ctx.Done()", true, false},
	{"waits for the client", "<-r.Context().Done()", false, true},
	{"waits for ever", "<-never", false, false},
	{"sends to nobody", "out <- 1", false, false},
	{"sends or ends", "select { case out <- 1: case <-ctx.Done(): }", true, false},
	{"streams", "for r.Context().Err() == nil { time.Sleep(time.Millisecond) }", false, true},
	{"streams until ctx", "for ctx.Err() == nil { time.Sleep(time.Millisecond) }", true, false},
}

// closings are how main stops the server.
var closings = []struct {
	name, src, before string
	waits             bool // for the requests
	stops             bool // Serve returns
	closes            bool // the connections, so the clients go
}{
	{"Shutdown", "srv.Shutdown(context.Background())", "", true, true, false},
	{"Shutdown with the ended ctx", "srv.Shutdown(ctx)", "", false, true, false},
	{"Shutdown with a limit", "with, free := context.WithTimeout(context.Background(), 20 * time.Millisecond); defer free(); srv.Shutdown(with)", "", false, true, false},
	{"Close", "srv.Close()", "", false, true, true},
	{"Shutdown, then Close", "with, free := context.WithTimeout(context.Background(), 20 * time.Millisecond); defer free(); if srv.Shutdown(with) != nil { srv.Close() }", "", false, true, true},
	{"nothing", "", "", false, false, false},
	{"by AfterFunc", "<-stopped", "stopped := make(chan int); context.AfterFunc(ctx, func() { srv.Shutdown(context.Background()); close(stopped) })", true, true, false},
}

// servings are how the server runs, and what main waits for at last.
var servings = []struct {
	name, src string
	serve     bool // for Serve to return
	requests  bool // for the requests, whatever stopped the server
}{
	{"left alone", "go srv.Serve(l); <-ctx.Done(); STOP", false, false},
	{"waited for", "served := make(chan error); go func() { served <- srv.Serve(l) }(); <-ctx.Done(); STOP; <-served", true, false},
	{"with its requests", "go srv.Serve(l); <-ctx.Done(); STOP; for reqs.Load() > 0 { time.Sleep(time.Millisecond) }", false, true},
}

const serverProgram = `package main

var never = make(chan int)
var reqs atomic.Int32

type api struct { ctx context.Context; out chan int }

func (a *api) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	ctx, out := a.ctx, a.out
	_, _ = ctx, out
	DO
}

func logged(h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { began := time.Now(); h.ServeHTTP(w, r); log.Println(r.URL, time.Since(began)) })
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	out := make(chan int)
	_ = out
	l, err := net.Listen("tcp", os.Getenv("POGO_ADDR"))
	if err != nil { log.Fatal(err) }
	HAS
	srv := &http.Server{Handler: HANDLER}
	BEFORE
	SERVE
}
`

func serverCases() (out []blockCase) {
	for i, d := range doings {
		for j, c := range closings {
			for k, s := range servings {
				if s.requests && !c.stops { // they may keep coming
					continue
				}
				h := answerers[(i+2*j+k)%len(answerers)]
				do, stop := d.src, c.src
				if s.requests {
					do = "reqs.Add(1); defer reqs.Add(-1); " + do
				}
				src := strings.NewReplacer("HAS", h.has, "HANDLER", h.handler, "BEFORE", c.before, "SERVE", s.src).Replace(serverProgram)
				src = strings.NewReplacer("DO", do, "STOP", stop).Replace(src)
				b := blockCase{name: strings.Join([]string{d.name, c.name, s.name, h.name}, "/"), src: importing(src, tablePkgs...), served: true}
				b.hangs = !c.stops && s.serve
				if !d.ends && (!d.client || !c.closes) && (c.waits || s.requests) && !b.hangs {
					b.hangs, b.client = true, d.client
				}
				out = append(out, b)
			}
		}
	}
	return out
}

// TestServers: whatever a request does, however the server is stopped, whatever main waits for.
func TestServers(t *testing.T) {
	proved(t, some(serverCases(), nth(11, 41)))
}

// TestServersForReal: the table knows the answers, with a client that stays.
func TestServersForReal(t *testing.T) {
	forReal(t, some(serverCases(), 13))
}
