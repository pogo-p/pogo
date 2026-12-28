package gen

import (
	"fmt"
	"strings"
	"testing"
)

const saysProgram = `package main

import ("context"; "os/signal"; "syscall")

type writer struct{ in chan int }

func (w *writer) run(ctx context.Context) { for { select { case <-ctx.Done(): return; case <-w.in: } } }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	%s
}
`

const transports = `
type slow struct{}

func (slow) RoundTrip(r *http.Request) (*http.Response, error) { return http.DefaultTransport.RoundTrip(r) }

type stuck struct{}

func (stuck) RoundTrip(r *http.Request) (*http.Response, error) { select {} }
`

// TestReturns: a send or a call with the comment comes back, and hangs without it. HERE is where the comment goes.
func TestReturns(t *testing.T) {
	for _, tc := range []struct{ name, with, without, src string }{
		{"a buffer with room", Proven, Possible, // it may not fill
			`w := &writer{in: make(chan int, 1000)}; done := make(chan int)
			go w.run(ctx); go func() { defer close(done); for ctx.Err() == nil { HERE
			w.in <- 1 } }(); <-ctx.Done(); <-done`},
		{"no buffer", Proven, Bug, `c := make(chan int); <-ctx.Done(); HERE
			c <- 1`},
		{"three times", Proven, Bug, `c := make(chan int); <-ctx.Done(); for range 3 { HERE
			c <- 1 }`},
		{"one that is received later", Proven, Bug, `c := make(chan int); HERE
			c <- 1
			<-ctx.Done(); <-c`},
		{"only the send below", Bug, Bug, `c := make(chan int); <-ctx.Done(); HERE
			c <- 1
			c <- 1`},
		{"not two lines above", Bug, Bug, `c := make(chan int); <-ctx.Done(); HERE

			c <- 1`},
		{"a closed channel", Bug, Bug, `c := make(chan int); close(c); <-ctx.Done(); HERE
			c <- 1`},
		{"a nil channel", Bug, Bug, `var c chan int; <-ctx.Done(); HERE
			c <- 1`},
		{"not a receive", Bug, Bug, `c := make(chan int); <-ctx.Done(); HERE
			<-c`},
		{"not a select", Bug, Bug, `c := make(chan int); <-ctx.Done(); HERE
			select { case c <- 1: case c <- 2: }`},
		{"only the request below", Bug, Bug, `<-ctx.Done(); HERE
			_, _ = http.Get("http://x")
			_, _ = http.Get("http://x")`},
		{"a request", Proven, Bug, `<-ctx.Done(); r, _ := http.NewRequest("GET", "http://x", nil); HERE
			_, _ = http.DefaultClient.Do(r)`},
		{"a request without one", Proven, Bug, `<-ctx.Done(); HERE
			_, _ = http.Get("http://x")`},
		{"a read", Proven, Bug, `c, err := net.Dial("tcp", "x:1"); if err != nil { return }; <-ctx.Done(); HERE
			_, _ = c.Read(make([]byte, 9))`},
		{"stdin", Proven, Bug, `<-ctx.Done(); HERE
			_, _ = os.Stdin.Read(make([]byte, 9))`},
		{"a reader that wraps it", Proven, Bug, `<-ctx.Done(); HERE
			_, _ = io.ReadAll(os.Stdin)`},
		{"a client's own transport", Proven, Bug, `c := &http.Client{Transport: slow{}}; <-ctx.Done(); r, _ := http.NewRequest("GET", "http://x", nil); HERE
			_, _ = c.Do(r)`},
		{"a transport that hangs by itself", Bug, Bug, `c := &http.Client{Transport: stuck{}}; <-ctx.Done(); r, _ := http.NewRequest("GET", "http://x", nil); HERE
			_, _ = c.Do(r)`},
	} {
		for _, says := range []string{"", "\n" + saysReturns + " it has room"} {
			want := tc.with
			if says == "" {
				want = tc.without
			}
			t.Run(fmt.Sprintf("%s/%t", tc.name, says != ""), func(t *testing.T) {
				t.Parallel()
				src := fmt.Sprintf(saysProgram, strings.Replace(tc.src, "HERE", says, 1))
				if strings.Contains(src, "Transport:") {
					src += transports
				}
				v := solve(t, program(t, importing(src, "io", "net", "net/http", "os")))
				expect(t, v, want)
				if want == Proven {
					expectTook(t, v, "returns: ", true)
				}
			})
		}
	}
}
