package gen

import (
	"strings"
	"testing"
)

// talks are what a connection's goroutine does with c.
var talks = []struct {
	name, src string
	ends      bool
	closed    bool // it ends once c is closed
	late      bool // it ends even if c comes too late to be closed
}{
	{"copies", "io.Copy(io.Discard, c)", false, true, false},
	{"reads", "buf := make([]byte, 64); for { if _, err := c.Read(buf); err != nil { return } }", false, true, false},
	{"reads lines", "in := bufio.NewScanner(c); for in.Scan() {}", false, true, false},
	{"has a deadline", "c.SetReadDeadline(time.Now().Add(20 * time.Millisecond)); buf := make([]byte, 64); for { if _, err := c.Read(buf); err != nil { return } }", true, false, false},
	{"is closed by ctx", "off := context.AfterFunc(ctx, func() { c.Close() }); defer off(); buf := make([]byte, 64); for { if _, err := c.Read(buf); err != nil { return } }", true, false, false},
	{"looks at ctx", "buf := make([]byte, 64); for ctx.Err() == nil { if _, err := c.Read(buf); err != nil { return } }", false, true, true},
	{"drops the error", "buf := make([]byte, 64); for { c.Read(buf) }", false, false, false},
	{"writes", `c.Write([]byte("x"))`, true, false, false},
	{"waits for ctx", "<-ctx.Done()", true, false, false},
	{"waits for ever", "<-never", false, false, false},
}

// hangups are how main stops them; closes: all connections, misses: but one that comes just then.
var hangups = []struct {
	name, src             string
	stops, closes, misses bool
}{
	{"nothing", "", false, false, false},
	{"closes the listener", "l.Close()", true, false, false},
	{"closes all", "l.Close(); mu.Lock(); over = true; for c := range conns { c.Close() }; mu.Unlock()", true, true, false},
	{"closes those there", "l.Close(); mu.Lock(); for c := range conns { c.Close() }; mu.Unlock()", true, true, true},
}

// leaves are what main waits for at last.
var leaves = []struct {
	name, src   string
	loop, conns bool
}{
	{"nothing", "", false, false},
	{"the loop", "<-looped", true, false},
	{"all", "<-looped; wg.Wait()", true, true},
	{"all, with a limit", "done := make(chan int); go func() { <-looped; wg.Wait(); close(done) }(); select { case <-done: case <-time.After(20 * time.Millisecond): }", false, false},
}

const connProgram = `package main

var never = make(chan int)

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	l, err := net.Listen("tcp", os.Getenv("POGO_ADDR"))
	if err != nil { log.Fatal(err) }
	var wg sync.WaitGroup
	var mu sync.Mutex
	over, conns, looped := false, map[net.Conn]bool{}, make(chan int)
	go func() {
		defer close(looped)
		for {
			c, err := l.Accept()
			if err != nil { return }
			mu.Lock()
			if over { mu.Unlock(); c.Close(); continue }
			conns[c] = true
			mu.Unlock()
			wg.Go(func() {
				defer func() { mu.Lock(); delete(conns, c); mu.Unlock(); c.Close() }()
				TALK
			})
		}
	}()
	<-ctx.Done()
	STOP
	LEAVE
}
`

func connCases() (out []blockCase) {
	for _, a := range talks {
		for _, h := range hangups {
			for _, w := range leaves {
				src := strings.NewReplacer("TALK", a.src, "STOP", h.src, "LEAVE", w.src).Replace(connProgram)
				b := blockCase{name: strings.Join([]string{a.name, h.name, w.name}, "/"), src: importing(src, tablePkgs...), served: true}
				b.hangs = w.loop && !h.stops
				if w.conns && !a.ends && !b.hangs && (!a.closed || !h.closes || h.misses && !a.late) {
					b.hangs, b.rare = true, h.misses && a.closed
				}
				out = append(out, b)
			}
		}
	}
	return out
}

// TestConns: whatever a connection's goroutine does, however they are stopped, whatever main waits for.
func TestConns(t *testing.T) {
	proved(t, some(connCases(), nth(11, 41)))
}

// TestConnsForReal: the table knows the answers, with a client that stays.
func TestConnsForReal(t *testing.T) {
	forReal(t, some(connCases(), 13))
}
