package gen

import (
	"strings"
	"testing"
)

// crashes are what may be done once, or not after something else: r and x are a *T.
var crashes = []struct {
	name, is, set, first, second string
	fatal                        bool // nothing recovers from it
}{
	{"close twice", "c chan int", "x.c = make(chan int)", "close(r.c)", "close(r.c)", false},
	{"send after close", "c chan int", "x.c = make(chan int, 2)", "close(r.c)", "r.c <- 1", false},
	{"send of a select after close", "c chan int", "x.c = make(chan int, 2)", "close(r.c)", "select { case r.c <- 1: default: }", false},
	{"Done too often", "wg sync.WaitGroup", "x.wg.Add(1)", "r.wg.Done()", "r.wg.Done()", false},
	{"Add below 0", "wg sync.WaitGroup", "x.wg.Add(2)", "r.wg.Add(-1)", "r.wg.Add(-2)", false},
	{"unlock twice", "mu sync.Mutex", "x.mu.Lock()", "r.mu.Unlock()", "r.mu.Unlock()", true},
	{"RUnlock twice", "mu sync.RWMutex", "x.mu.RLock()", "r.mu.RUnlock()", "r.mu.RUnlock()", true},
	{"panic", "n atomic.Int32", "", "r.n.Add(1)", `if r.n.Load() > 0 { panic("late") }`, false},
}

// guards keep the second from being done after the first, or fail to. DO is one of the two.
var guards = []struct {
	name, is, src string
	works         string // when only one of the two is done: always, never, or in turn, if they aren't done at the same time
}{
	{"none", "", "DO", never},
	{"Once", "once sync.Once", "r.once.Do(func() { DO })", always},
	{"a Once each", "", "func() { var once sync.Once; once.Do(func() { DO }) }()", never},
	{"flag under a lock", "g sync.Mutex; did bool", "r.g.Lock(); if !r.did { r.did = true; DO }; r.g.Unlock()", always},
	{"flag looked at too early", "g sync.Mutex; did bool", "func() { r.g.Lock(); did := r.did; r.g.Unlock(); if !did { DO; r.g.Lock(); r.did = true; r.g.Unlock() } }()", inTurn},
	{"Swap", "did atomic.Bool", "if !r.did.Swap(true) { DO }", always},
	{"CompareAndSwap", "did atomic.Int32", "if r.did.CompareAndSwap(0, 1) { DO }", always},
	{"Load and Store", "did atomic.Bool", "if !r.did.Load() { DO; r.did.Store(true) }", inTurn},
	{"token", "token chan int", "select { case <-r.token: DO; default: }", always},
	{"recover", "", "func() { defer func() { _ = recover() }(); DO }()", ofPanics},
	{"recover too deep", "", "func() { defer func() { func() { _ = recover() }() }(); DO }()", never},
}

const (
	always   = "always"
	never    = "never"
	inTurn   = "in turn"
	ofPanics = "of panics" // but not a fatal error
)

// doers are the two that do it; T has all of it.
var doers = []struct {
	name, src string
	inTurn    bool
}{
	{"goroutines", "wg.Go(func() { r := AT; ONE }); wg.Go(func() { r := AT; TWO }); wg.Wait()", false},
	{"one after the other", "wg.Go(func() { r := AT; ONE; TWO }); wg.Wait()", true},
	{"main and a goroutine", "wg.Go(func() { r := AT; <-ctx.Done(); ONE }); <-ctx.Done(); r := AT; TWO; wg.Wait()", false},
	{"deferred", "func() { r := AT; defer func() { TWO }(); ONE }()", true},
	{"the context and main", "context.AfterFunc(ctx, func() { r := AT; ONE }); <-ctx.Done(); r := AT; TWO; time.Sleep(time.Millisecond)", false},
	{"by a method", "wg.Go(func() { r := AT; r.two() }); r := AT; r.one(); wg.Wait()", false},
	{"timer", "time.AfterFunc(time.Millisecond, func() { r := AT; ONE }); <-ctx.Done(); r := AT; TWO", false},
}

const crashProgram = `package main

type T struct { IS; IF }
` + reachDecls + `
func (r *T) one() { ONE }
func (r *T) two() { TWO }

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
	defer stop()
	var wg sync.WaitGroup
	HAS
	_, _, _ = ctx, x, &wg
	SET
	DOERS
	<-ctx.Done()
}
`

func crashCases() (out []blockCase) {
	for i, c := range crashes {
		for j, g := range guards {
			for k, d := range doers {
				r := reaches[(3*i+j+2*k)%len(reaches)]
				if strings.Contains(r.has, "refs") { // each comes to it once
					r = reaches[0]
				}
				set := c.set
				if g.name == "token" {
					set += "; x.token = make(chan int, 1); x.token <- 1"
				}
				is := strings.Trim(c.is+"; "+g.is, "; ")
				of := func(do string) string { return strings.ReplaceAll(g.src, "DO", do) }
				src := strings.NewReplacer("IS; IF", is, "HAS", r.has, "SET", set, "DOERS", d.src).Replace(crashProgram)
				src = strings.NewReplacer("AT", r.at, "ONE", of(c.first), "TWO", of(c.second)).Replace(src)
				out = append(out, blockCase{name: strings.Join([]string{c.name, g.name, d.name, r.name}, "/"), src: importing(src, tablePkgs...), hangs: crashed(c.fatal, g.works, d.inTurn), rare: !d.inTurn})
			}
		}
	}
	return out
}

// crashed: some order of the two crashes the process.
func crashed(fatal bool, works string, turns bool) bool {
	return works == never || works == inTurn && !turns || works == ofPanics && fatal
}

// TestCrashes: what may be done once is done twice, whoever does it and whatever is to keep them from it.
func TestCrashes(t *testing.T) {
	proved(t, some(crashCases(), nth(5, 41)))
}

// TestCrashesForReal: the table knows the answers.
func TestCrashesForReal(t *testing.T) {
	forReal(t, some(crashCases(), 17))
}
