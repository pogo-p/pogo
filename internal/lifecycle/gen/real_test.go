package gen

import (
	"bytes"
	"context"
	"flag"
	"fmt"
	"go/format"
	"math/rand/v2"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
)

var (
	realFirst = flag.Int("real.first", 0, "TestRealRuns: the first seed")
	realCount = flag.Int("real.count", 60, "TestRealRuns: how many random programs")
	realRuns  = flag.Int("real.runs", 25, "TestRealRuns: how often each one runs")
	realOdd   = flag.Bool("real.odd", false, "TestRealRuns: with what odds do")
	realExits = flag.Bool("real.exits", false, "TestRealRuns: with what ends the process at once")
	realEnds  = flag.Bool("real.ends", false, "TestRealRuns: goroutines that wait for each other's end")
	realSmall = flag.Int("real.small", 3, "TestRealRuns: how many of the failing ones to cut down")
	realOpen  = flag.Bool("real.open", false, "TestRealRuns: with the channels, locks and counts in package variables, and more goroutines")
)

// TestRealRuns: a random program whose model is proven ends each time it runs for real, with random pauses and a signal
// at a random time. One that doesn't is cut down to a small one that doesn't either.
func TestRealRuns(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("Windows can't send a program these signals")
	}
	if signal.Ignored(os.Interrupt) { // the programs would ignore it too, until they ask for it
		signal.Notify(make(chan os.Signal, 1), os.Interrupt)
	}
	progs, bugs := make([]*tape, *realCount), make([]*tape, *realCount)
	var wg sync.WaitGroup
	slots := make(chan struct{}, 4)
	for i := range progs {
		wg.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			seed := *realFirst + i
			tp := &tape{seed: seed, rng: rand.New(rand.NewPCG(uint64(seed), 0)), odd: *realOdd, exits: *realExits} //nolint:gosec // programs, not secrets
			switch src := tp.program(); check(t, src) {
			case Proven:
				progs[i] = tp
			case Bug:
				bugs[i] = tp
			}
		})
	}
	wg.Wait()
	none := func(tp *tape) bool { return tp == nil }
	progs, bugs = slices.DeleteFunc(progs, none), slices.DeleteFunc(bugs, none)
	t.Logf("%d of %d proven", len(progs), *realCount)
	how := realRun(t, slices.Concat(progs, bugs))
	falseAlarms(t, bugs, how[len(progs):])
	if len(progs)*8 < *realCount && !*realOdd {
		t.Errorf("only %d of %d programs proven: too few to tell anything", len(progs), *realCount)
	}
	left := *realSmall
	for i := range progs {
		if how[i] != "" {
			small := ""
			if left--; left >= 0 {
				small = "\ncut down:\n" + shrink(t, progs[i]).program()
			}
			t.Errorf("seed %d: proven, but a run %s:\n%s%s", progs[i].seed, how[i], progs[i].program(), small)
		}
	}
}

// falseAlarms logs the programs with a sure bug that no run shows. The runs may have missed it: it fails none.
func falseAlarms(t *testing.T, bugs []*tape, how []string) {
	t.Helper()
	var seeds []int
	for i, tp := range bugs {
		if how[i] == "" {
			seeds = append(seeds, tp.seed)
			if *realCount == 1 {
				t.Log(tp.program())
			}
		}
	}
	t.Logf("%d with a sure bug, not seen in %d runs of seeds %v", len(bugs), *realRuns, seeds)
}

// tape is a program as the numbers its choices came to. Read past its end it gives 0, the plainest choice.
type tape struct {
	seed  int
	rng   *rand.Rand // nil: replayed
	took  []int
	at    int
	depth int
	names int
	wide  bool // it uses what wides do too
	renew bool // or what renews do
	back  bool // its flag is set back too
	exits bool // or what quits do
	odd   bool // and what odds do
}

func (tp *tape) n(most int) int {
	defer func() { tp.at++ }()
	if tp.at < len(tp.took) {
		return tp.took[tp.at] % most
	}
	if tp.rng == nil {
		return 0
	}
	tp.took = append(tp.took, tp.rng.IntN(most))
	return tp.took[tp.at]
}

func (tp *tape) pick(s ...string) string { return s[tp.n(len(s))] }
func (tp *tape) ch() string              { return tp.pick("a", "b", "c") }
func (tp *tape) ctx() string             { return tp.pick("ctx", "sub") }

// stmts are the kinds of statement; the first plainStmts of them hold no block.
var stmts []func(tp *tape) string

func init() {
	stmts = []func(tp *tape) string{
		func(*tape) string { return "" },
		func(tp *tape) string { return tp.ch() + " <- 1" },
		func(tp *tape) string { return tp.ch() + " <- 1" },
		func(tp *tape) string { return "<-" + tp.ch() },
		func(tp *tape) string { return "<-" + tp.ch() },
		func(tp *tape) string { return "close(" + tp.ch() + ")" },
		func(*tape) string { return "wg.Wait()" },
		func(*tape) string { return "cancel()" },
		func(tp *tape) string { return "<-" + tp.ctx() + ".Done()" },
		func(tp *tape) string { return "<-" + tp.ctx() + ".Done()" },
		func(tp *tape) string { return "if " + tp.ctx() + ".Err() != nil { return }" },
		func(tp *tape) string { return "for range " + tp.ch() + " { }" },
		func(tp *tape) string { return "if _, ok := <-" + tp.ch() + "; !ok { return }" },
		func(tp *tape) string {
			return "mu.Lock(); " + tp.pick("cancel()", tp.ch()+" <- 1", "<-"+tp.ch()) + "; mu.Unlock()"
		},
		func(tp *tape) string { return "if mu.TryLock() { " + tp.pick("", "cancel(); ") + "mu.Unlock() }" },
		func(tp *tape) string {
			return "time.AfterFunc(time.Millisecond, func() { " + tp.pick("cancel()", "mu.Lock(); mu.Unlock()") + " })"
		},
		func(*tape) string { return "k.mu.Lock(); k.stop(); k.mu.Unlock()" },
		func(tp *tape) string {
			return "k.mu.Lock(); k.stop = " + tp.pick("cancel", "func() {}") + "; k.mu.Unlock()"
		},
		(*tape).restart, (*tape).restart,
		(*tape).sel, (*tape).sel, (*tape).sel,
		func(tp *tape) string { return fmt.Sprintf("for range %d { %s }", 2+tp.n(2), tp.block(1)) },
		func(tp *tape) string { return "for ctx.Err() == nil { " + tp.sel() + " }" },
		func(tp *tape) string { f := tp.name(); return f + " := func() { " + tp.block(1) + " }; " + f + "()" },
		func(tp *tape) string {
			f := tp.name()
			return "for _, " + f + " := range []func(){func() { " + tp.block(1) + " }, func() { " + tp.block(1) + " }} { " + f + "() }"
		},
		(*tape).list, (*tape).list,
		(*tape).defers,
		func(tp *tape) string { return "once.Do(func() { " + tp.block(1) + " })" },
		func(tp *tape) string { return "wg.Go(func() { " + tp.block(1) + " })" },
	}
}

const plainStmts = 20

// odds are kinds of Go that the others lack. Those from oddPlain on hold a block.
var odds []func(tp *tape) string

func init() {
	is := func(s string) func(*tape) string { return func(*tape) string { return s } }
	S := func(tp *tape) string { return tp.block(1) }
	few := "len(os.Args) > 1"
	odds = []func(tp *tape) string{
		(*tape).job, (*tape).job, (*tape).job,
		func(tp *tape) string {
			x := tp.name()
			return x + " := " + tp.ch() + "; if " + few + " { " + x + " = nil }; select { case <-" + x + ": case <-" + tp.ctx() + ".Done(): }"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + " := time.NewTimer(time.Millisecond); if !" + x + ".Stop() { <-" + x + ".C }" + tp.pick("", "; "+x+".Reset(time.Millisecond); <-"+x+".C", "; <-"+x+".C")
		},
		func(tp *tape) string {
			x := tp.name()
			return x + ", end" + x + " := context.WithTimeout(" + tp.pick("ctx", "sub", "context.Background()", "context.WithoutCancel(sub)") + ", time.Millisecond); defer end" + x + "(); <-" + x + ".Done()"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + ", end" + x + " := context.WithCancelCause(sub); defer end" + x + "(nil); " + tp.pick("end"+x+"(io.EOF); ", "") + "if context.Cause(" + x + ") != nil { " + tp.pick("return", "cancel()", "<-"+tp.ch()) + " }"
		},
		is("func() { defer func() { _ = recover() }(); close(a) }()"),
		func(tp *tape) string {
			return "func() { defer func() { _ = recover() }(); " + tp.ch() + " <- 1 }()"
		},
		func(tp *tape) string {
			return "for _, x := range []chan int{" + tp.ch() + ", " + tp.ch() + "} { " + tp.pick("<-x", "x <- 1", "close(x)") + " }"
		},
		func(tp *tape) string {
			return "for i := range 2 { go func() { " + tp.pick("[2]chan int{a, b}[i] <- 1", "<-[2]chan int{a, b}[i]") + " }() }"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + " := map[string]chan int{\"a\": a, \"b\": b}; " + tp.pick("<-"+x+"[\"a\"]", x+"[\"b\"] <- 1", "close("+x+"[\"a\"])", "if y, ok := "+x+"[\"c\"]; ok { <-y }")
		},
		func(tp *tape) string { return "put(" + tp.ch() + ", 1)" },
		func(tp *tape) string { return "_ = first(" + tp.ch() + ", " + tp.ch() + ")" },
		func(tp *tape) string {
			x := tp.name()
			return x + " := &guarded{c: " + tp.ch() + "}; go func() { " + x + ".Lock(); defer " + x + ".Unlock(); " + tp.pick("<-"+x+".c", x+".c <- 1", "") + " }(); " + x + ".Lock(); " + tp.pick("", x+".c = nil; ") + x + ".Unlock()"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + " := wg.Wait; " + tp.pick("", "defer ", "go ") + x + "()"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + " := func() <-chan int { o := make(chan int); go func() { defer close(o); " + tp.pick("o <- 1", "select { case o <- 1: case <-ctx.Done(): }", "<-ctx.Done()") + " }(); return o }; " + tp.pick("<-"+x+"()", "for range "+x+"() { }", x+"()")
		},
		func(tp *tape) string {
			return "for x := range " + tp.ch() + " { if x > 0 { break } }"
		},
		func(tp *tape) string {
			x := tp.name()
			return "var " + x + " atomic.Pointer[guarded]; " + x + ".Store(&guarded{c: " + tp.ch() + "}); " + "if y := " + x + ".Load(); y != nil { <-y.c }"
		},
		is("go func() { defer wg.Wait(); runtime.Goexit() }()"),

		func(tp *tape) string {
			x := tp.name()
			return x + " := context.AfterFunc(" + tp.ctx() + ", func() { " + S(tp) + " }); if " + tp.pick("", "!") + x + "() { " + S(tp) + " }"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + " := sync.OnceFunc(func() { " + S(tp) + " }); " + x + "(); " + tp.pick("", "go ") + x + "()"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + " := sync.OnceValue(func() int { " + tp.pick("<-"+tp.ch(), "close("+tp.ch()+")", "cancel()") + "; return 2 }); _ = " + x + "(); _ = " + x + "()"
		},
		func(tp *tape) string {
			x := tp.name()
			return x + ":\nfor { select { case <-" + tp.ch() + ": " + tp.pick("break ", "continue ") + x + "\ncase <-" + tp.ctx() + ".Done(): " + S(tp) + "; break " + x + " } }"
		},
		func(tp *tape) string {
			return "switch { case " + few + ": " + S(tp) + "; " + tp.pick("fallthrough", "") + "\ncase " + tp.ctx() + ".Err() != nil: " + S(tp) + "\ndefault: " + S(tp) + " }"
		},
		func(tp *tape) string {
			return "for x := range func(yield func(int) bool) { if yield(1) { " + tp.pick("yield(2)", "<-"+tp.ch(), "") + " } } { _ = x; " + S(tp) + "; " + tp.pick("", "break", "continue") + " }"
		},
		func(tp *tape) string {
			return "func() { mu.Lock(); defer mu.Unlock(); " + S(tp) + " }()"
		},
		func(tp *tape) string {
			return "func() { defer func() { if recover() != nil { " + S(tp) + " } }(); " + S(tp) + "; panic(1) }()"
		},
	}
}

const oddPlain = 20

// job makes the object in last anew, or uses it and its lock.
func (tp *tape) job() string {
	x := tp.name()
	return tp.pick("last.set(&job{})", "for range 2 { last.set(&job{}) }", "for range 2 { "+x+" := &job{}; last.set("+x+"); "+x+".add(); time.Sleep(1) }",
		"last.count()", "if "+x+" := last.get(); "+x+" != nil { "+x+".add() }",
		"if "+x+" := last.get(); "+x+" != nil { "+x+".mu.Lock(); "+tp.pick(x+".n++", x+".n++", "time.Sleep(1)", "<-"+tp.ch(), "if len(os.Args) > 1 { return }")+"; "+x+".mu.Unlock() }")
}

// quits are kinds that may end the process.
var quits = []func(tp *tape) string{
	func(*tape) string { return "os.Exit(1)" },
	func(*tape) string { return "if ctx.Err() != nil { os.Exit(1) }" },
	func(*tape) string { return "if len(os.Args) > 1 { os.Exit(1) }" },
	func(tp *tape) string { return "go func() { <-" + tp.ctx() + ".Done(); os.Exit(1) }()" },
	func(tp *tape) string {
		return "select { case <-" + tp.ch() + ": case <-time.After(time.Second): os.Exit(1) }"
	},
	func(tp *tape) string {
		return "for { if len(os.Args) > 1 { break }; " + tp.pick("", "time.Sleep(1)") + " }; os.Exit(1)"
	},
	func(*tape) string { return "if len(os.Args) > 2 { panic(1) }" },
	func(tp *tape) string {
		n := tp.name()
		return n + " := 0; for i := range 10 { " + n + " += i * i }; if " + n + " > 20 { os.Exit(1) }"
	},
	func(tp *tape) string {
		return "if err := func() error { " + tp.pick("", "<-ctx.Done(); ") + "if len(os.Args) > 1 { return io.EOF }; return " + tp.pick("nil", "ctx.Err()") + " }(); err != nil { os.Exit(1) }"
	},
}

// renews are kinds that make channels anew, in fields and in what is sent. None holds a block.
var renews = []func(tp *tape) string{
	(*tape).open, (*tape).open, (*tape).open,
	(*tape).shut, (*tape).shut, (*tape).shut,
	(*tape).ask, (*tape).ask, (*tape).ask,
	(*tape).answer, (*tape).answer, (*tape).answer,
	func(tp *tape) string {
		return tp.locked("k.open = " + tp.pick("nil", tp.ch(), "k.shut", "make(chan int)"))
	},
	func(tp *tape) string { return "<-k." + tp.pick("open", "shut") },
	func(tp *tape) string { return "k." + tp.pick("open", "shut") + " <- 1" },
	func(tp *tape) string {
		return "select {\ncase <-k.open:\ncase <-" + tp.pick("k.shut", "ctx.Done()") + ":\n}"
	},
	func(tp *tape) string {
		return "chans <- " + tp.pick("k.open", "k.shut", tp.ch(), "make(chan int)", "nil")
	},
	func(tp *tape) string {
		return "{\nx := <-chans\n" + tp.pick("<-x", "x <- 1", "close(x)", "k.open = x") + "\n}"
	},
	func(tp *tape) string {
		x := tp.name()
		return x + " := k.open\n_ = " + x + "\n" + tp.open() + "\n" + tp.pick("<-"+x, x+" <- 1", "close("+x+")")
	},
}

func (tp *tape) locked(s string) string {
	return tp.pick("k.mu.Lock()\n"+s+"\nk.mu.Unlock()", "k.mu.Lock()\n"+s+"\nk.mu.Unlock()", s)
}

// open has k's fields hold new channels, and starts who waits on one and closes the other.
func (tp *tape) open() string {
	x, y := tp.name(), tp.name()
	size := tp.pick("", ", 1")
	return tp.locked(tp.pick("", "", "if k.open != nil { close(k.open) }\n", "if k.open != nil { return }\n") +
		"k.open = make(chan int" + size + ")\nk.shut = make(chan int" + size + ")\n" + x + ", " + y + " := k.open, k.shut\n_, _ = " + x + ", " + y + "\n" +
		tp.pick("go func() { <-"+x+"; close("+y+") }()", "wg.Go(func() { <-"+x+"; "+y+" <- 1 })", "go func() { <-k.open; close(k.shut) }()",
			"wg.Go(func() { select { case <-"+x+": case <-ctx.Done(): }; close("+y+") })", ""))
}

func (tp *tape) shut() string {
	x, y := tp.name(), tp.name()
	return tp.pick(
		tp.locked("close(k.open)\n<-k.shut"),
		tp.locked("if k.open != nil {\nclose(k.open)\n<-k.shut\nk.open = nil\n}"),
		"k.mu.Lock()\n"+x+", "+y+" := k.open, k.shut\nk.mu.Unlock()\nif "+x+" != nil {\nclose("+x+")\n<-"+y+"\n}",
		tp.locked("k.open <- 1\n<-k.shut"))
}

// ask sends a channel to answer on, most of the time.
func (tp *tape) ask() string {
	r := tp.name()
	on, amp := "asks", ""
	if tp.n(3) == 0 {
		on, amp = "refs", "&"
	}
	made := tp.pick("make(chan int)", "make(chan int, 1)", "make(chan int)", "k.open", tp.ch())
	return "{\n" + tp.pick(r+" := "+amp+"req{reply: "+made+"}\n", r+" := "+amp+"req{}\n"+r+".reply = "+made+"\n",
		r+" := "+amp+"req{reply: nil}\nif rand.IntN(2) == 0 { "+r+".reply = "+made+" }\n") +
		tp.pick(on+" <- "+r+"\n", "select {\ncase "+on+" <- "+r+":\ncase <-ctx.Done():\nreturn\n}\n") +
		tp.pick("", "", "", r+".reply = make(chan int)\n") +
		tp.pick("<-"+r+".reply\n", "<-"+r+".reply\n", "select {\ncase <-"+r+".reply:\ncase <-ctx.Done():\n}\n", "") + "}"
}

func (tp *tape) answer() string {
	r := tp.name()
	on := tp.pick("asks", "asks", "refs")
	does := tp.pick(r+".reply <- 1", r+".reply <- 1", "close("+r+".reply)", "if "+r+".reply != nil { "+r+".reply <- 1 }", "select { case "+r+".reply <- 1: default: }",
		r+".reply = make(chan int, 1); "+r+".reply <- 1", "go func() { "+r+".reply <- 1 }()", "k.open = "+r+".reply", "_ = "+r)
	return tp.pick(
		r+" := <-"+on+"\n"+does,
		"select {\ncase "+r+" := <-"+on+":\n"+does+"\ncase <-ctx.Done():\n}",
		"for ctx.Err() == nil {\nselect {\ncase "+r+" := <-"+on+":\n"+does+"\ncase <-ctx.Done():\n}\n}",
		"for "+r+" := range "+on+" {\n"+does+"\n}")
}

// wides are more kinds, of what wide sets up: the first widePlain of them hold no block.
var wides []func(tp *tape) string

const widePlain = 40

func init() {
	is := func(s string) func(*tape) string { return func(*tape) string { return s } }
	wides = []func(tp *tape) string{
		is("rw.Lock(); rw.Unlock()"),
		is("k.mu.Lock(); if k.own == nil { k.own = make(chan int) }; k.mu.Unlock()"),
		is("k.mu.Lock(); if k.own != nil { close(k.own); k.own = nil }; k.mu.Unlock()"),
		func(tp *tape) string {
			return "{ k.mu.Lock(); own := k.own; k.mu.Unlock(); " + tp.pick("if own != nil { <-own }", "<-own", "select { case <-own: case <-"+tp.ctx()+".Done(): }") + " }"
		},
		func(tp *tape) string {
			return "k.mu.Lock(); if k.err == nil { k.err = " + tp.pick("errors.New(\"x\")", tp.ctx()+".Err()", "nil") + "; " + tp.pick("close("+tp.ch()+")", "cancel()") + " }; k.mu.Unlock()"
		},
		is("k.mu.Lock(); if k.end != nil { k.end(); k.end = nil }; k.mu.Unlock()"),
		is("k.mu.Lock(); if k.end == nil { k.end = cancel }; k.mu.Unlock()"),
		is("k.mu.Lock(); k.ends = append(k.ends, cancel); k.mu.Unlock()"),
		is("{ c, end := context.WithCancel(context.Background()); k.mu.Lock(); k.ends = append(k.ends, end); k.mu.Unlock(); wg.Go(func() { <-c.Done() }) }"),
		is("k.mu.Lock(); for _, f := range k.ends { f() }; k.mu.Unlock()"),
		is("left.Add(1)"),
		func(tp *tape) string {
			return "if left.Add(-1) == 0 { " + tp.pick("close("+tp.ch()+")", "cancel()", "<-"+tp.ch()) + " }"
		},
		func(tp *tape) string {
			return tp.pick("for left.Load() > 0 { time.Sleep(time.Millisecond) }", "if left.Load() != 1 { return }", "left.Store(2)")
		},
		is("k.mu.Lock(); k.n++; k.mu.Unlock()"),
		func(tp *tape) string {
			return "k.mu.Lock(); k.n--; if k.n == 0 { " + tp.pick("close("+tp.ch()+")", "k.stop()") + " }; k.mu.Unlock()"
		},
		func(tp *tape) string {
			return tp.pick("up.Store(false)", "if up.CompareAndSwap(true, false) { "+tp.ch()+" <- 1 }", "if up.Swap(false) { <-"+tp.ch()+" }")
		},
		func(tp *tape) string {
			return "rw.RLock(); " + tp.pick("", "<-"+tp.ch(), tp.ch()+" <- 1", "rw.RLock(); rw.RUnlock()") + "; rw.RUnlock()"
		},
		is("if rw.TryRLock() { rw.RUnlock() }"),
		is("<-sigs"), is("<-sigs"),
		is("signal.Stop(sigs)"),
		is("select { case <-sigs: case <-ctx.Done(): }"),
		is("_ = g.Wait()"), is("_ = g.Wait()"),
		is("<-gctx.Done()"),
		is("d.do()"), is("d.do()"),
		is("big <- 1"),
		is("<-big"),
		func(tp *tape) string {
			return "for range " + tp.pick("rand.IntN(4)", "17", "18", "cap(big)") + " { big <- 1 }"
		},
		func(tp *tape) string {
			return "for range " + tp.pick("rand.IntN(3)", "len(os.Args)-1") + " { <-" + tp.ch() + " }"
		},
		func(tp *tape) string {
			return "select { case big <- 1: default: " + tp.pick("", "return", "cancel()") + " }"
		},
		is("up.Store(true)"),
		is("if up.Load() { return }"),
		is("for !up.Load() { time.Sleep(time.Millisecond) }"),
		func(tp *tape) string {
			return "if " + tp.pick("up.CompareAndSwap(false, true)", "!up.Swap(true)") + " { " + tp.pick("close("+tp.ch()+")", "cancel()", "wg.Wait()") + " }"
		},
		is("k.mu.Lock(); k.done = true; k.mu.Unlock()"),
		func(tp *tape) string {
			return "k.mu.Lock(); if !k.done { k.done = true; " + tp.pick("close("+tp.ch()+")", "k.stop()") + " }; k.mu.Unlock()"
		},
		is("if k.isDone() { return }"),
		func(tp *tape) string {
			if !tp.back {
				return "for !k.isDone() { time.Sleep(time.Millisecond) }"
			}
			return "k.mu.Lock(); k.done = false; k.mu.Unlock()"
		},
		func(tp *tape) string { return "if rand.IntN(2) == 0 { " + tp.block(1) + " }" },
		func(tp *tape) string {
			return "g.Go(func() error { func() { " + tp.block(1) + " }()\nreturn " + tp.pick("nil", "errors.New(\"x\")", "ctx.Err()") + " })"
		},
		func(tp *tape) string {
			return "g.Go(func() error { func() { " + tp.block(1) + " }()\nreturn " + tp.pick("nil", "errors.New(\"x\")", "gctx.Err()") + " })"
		},
		func(tp *tape) string { return "k.set(" + tp.pick("nil", "nil", tp.ch(), "make(chan int, 1)") + ")" },
		func(tp *tape) string {
			return tp.pick("<-k.get()", "k.get() <- 1", "if own := k.get(); own != nil { close(own) }", "if own := k.get(); own != nil { <-own }", "select { case <-k.get(): case <-"+tp.ctx()+".Done(): }")
		},
		func(*tape) string { return "lg.Print(1)" },
		func(tp *tape) string {
			return "lg.SetOutput(written{func() { " + tp.block(1) + " }})"
		},
		func(tp *tape) string {
			n := tp.pick("1", "1", "2")
			return "if sem.Acquire(" + tp.pick("ctx", "sub", "context.Background()") + ", " + n + ") == nil { " + tp.pick("", tp.block(1)) + "\n" + tp.pick("sem.Release("+n+")", "go sem.Release("+n+")", "defer sem.Release("+n+")", "") + " }"
		},
		func(tp *tape) string {
			return "if sem.TryAcquire(1) { " + tp.pick("sem.Release(1)", "defer sem.Release(1)", "") + " }"
		},
		func(tp *tape) string { return "_ = fmt.Sprint(shown{func() { " + tp.block(1) + " }})" },
		func(tp *tape) string {
			return "slices.SortFunc([]int{2, 1}, func(x, y int) int { func() { " + tp.block(1) + " }()\nreturn x - y })"
		},
		func(tp *tape) string {
			return "_ = slices.ContainsFunc([]int{1, 2}, func(int) bool { func() { " + tp.block(1) + " }()\nreturn " + tp.pick("false", "true", "rand.IntN(2) == 0") + " })"
		},
	}
}

// widen sets up what wides use.
func (tp *tape) widen() string {
	var b strings.Builder
	fmt.Fprintf(&b, "big := make(chan int, %s)\n", tp.pick("17", "20", "rand.IntN(3)", "len(os.Args)"))
	fmt.Fprintf(&b, "sigs := make(chan os.Signal, 1)\n%s\n", tp.pick("signal.Notify(sigs, syscall.SIGTERM)", "signal.Notify(sigs, os.Interrupt, syscall.SIGTERM)", ""))
	fmt.Fprintf(&b, "g, gctx := errgroup.WithContext(%s)\n%s\n", tp.pick("ctx", "context.Background()", "sub"),
		tp.pick("", "", "g.SetLimit(1)", "g.SetLimit(2)", "g.SetLimit(-1)", "g.SetLimit(1 + rand.IntN(2))"))
	b.WriteString("var rw sync.RWMutex\nvar up atomic.Bool\nvar left atomic.Int64\n_, _, _, _, _, _, _ = big, sigs, g, gctx, &rw, &up, &left\n")
	tp.back = tp.n(4) == 1
	b.WriteString("sem := semaphore.NewWeighted(" + tp.pick("1", "2", "3") + ")\n_ = sem\n")
	b.WriteString("k.c = " + tp.ch() + "\nlg := log.New(io.Discard, \"\", 0)\n_ = lg\n")
	b.WriteString("var d doer = doNot{}\n_ = d\n" + tp.pick("", "if rand.IntN(2) == 0 ") + "{ d = doIt{func() { " + tp.block(1) + " }} }\n")
	return b.String()
}

// defers is a loop that defers something of its own each round.
func (tp *tape) defers() string {
	x := tp.name()
	what := "defer func() { " + tp.pick("", "", "_ = recover(); ") + tp.pick("<-"+x, x+" <- 1", "close("+x+")", tp.block(1)) + " }()"
	if tp.n(2) == 0 {
		return "func() { for _, " + x + " := range []chan int{" + tp.ch() + ", " + tp.ch() + "} { _ = " + x + "; " + what + " } }()"
	}
	round := tp.pick("i == 0", "i > 0", "i < 5", "rand.IntN(2) == 0")
	return fmt.Sprintf("func() { for i := range %d { _ = i; %s := make(chan int, 1); if %s { %s <- 1 }; %s; %s } }()", 2+tp.n(2), x, round, x, what, tp.pick("", tp.block(1)))
}

func (tp *tape) name() string {
	tp.names++
	return "f" + strconv.Itoa(tp.names)
}

func (tp *tape) sel() string {
	var b strings.Builder
	b.WriteString("select {\n")
	for range 1 + tp.n(2) {
		c := tp.ch()
		b.WriteString("case " + tp.pick("<-"+c, c+" <- 1") + ":\n" + tp.pick("", "return", tp.block(1)) + "\n")
	}
	switch tp.n(5) {
	case 0, 1:
		b.WriteString("case <-" + tp.ctx() + ".Done():\n" + tp.pick("", "return") + "\n")
	case 2:
		b.WriteString("default:\n")
	case 3:
		b.WriteString("case <-time.After(time.Millisecond):\n")
	}
	return b.String() + "}"
}

// restart has k's field hold the cancel function of a new context.
func (tp *tape) restart() string {
	old := tp.pick("k.stop(); ", "if k.stop != nil { k.stop() }; ", "old := k.stop; defer old(); ", "")
	return "func() { k.mu.Lock(); defer k.mu.Unlock(); " + old + "own, stop := context.WithCancel(" + tp.pick("context.Background()", "ctx", "sub") +
		"); k.stop = stop; " + tp.pick("wg.Go(func() { <-own.Done() })", "go func() { <-own.Done(); "+tp.ch()+" <- 1 }()") + " }()"
}

// list is a loop over functions of which some are appended, maybe.
func (tp *tape) list() string {
	l, f := tp.name(), tp.name()
	fn := func() string { return "func() { " + tp.block(1) + " }" }
	var b strings.Builder
	b.WriteString(l + " := []func(){" + fn() + "}\n")
	for range 1 + tp.n(2) {
		add := l + " = append(" + l + ", " + fn() + ")"
		b.WriteString(tp.pick(add, "if rand.IntN(2) == 0 { "+add+" }", "if rand.IntN(2) == 0 { "+add+" } else { "+l+" = append("+l+", "+fn()+") }") + "\n")
	}
	kept := tp.name()
	b.WriteString(kept + " := func() {}\n_ = " + kept + "\nfor _, " + f + " := range " + l + " { " + tp.pick("_ = "+f+"; ", kept+" = "+f+"; ") +
		tp.pick(f+"()", "wg.Go("+f+")", "go "+f+"()", "wg.Go(func() { "+kept+"() })") + " }\n" + tp.pick("", kept+"()"))
	return b.String()
}

// block is n statements, plain ones two blocks down.
func (tp *tape) block(n int) string {
	tp.depth++
	defer func() { tp.depth-- }()
	kinds := stmts
	if tp.depth > 2 {
		kinds = stmts[:plainStmts]
	}
	more := wides
	if tp.depth > 2 {
		more = wides[:widePlain]
	}
	if tp.renew {
		more = renews
	}
	var ls []string
	for range n {
		from := kinds
		if (tp.wide || tp.renew) && tp.n(2) == 1 {
			from = more
		}
		switch {
		case tp.exits && tp.n(12) == 0:
			from = quits
		case tp.odd && tp.n(3) == 0:
			from = odds
			if tp.depth > 2 {
				from = odds[:oddPlain]
			}
		}
		ls = append(ls, from[tp.n(len(from))](tp))
	}
	return strings.Join(ls, "\n")
}

// ends is a program of goroutines that wait for each other's end, and for what main does between waiting for theirs.
func (tp *tape) ends() string {
	tp.at, tp.names, tp.depth = 0, 0, 0
	var b strings.Builder
	n := 2 + tp.n(3)
	b.WriteString("sub, cancel := context.WithCancel(ctx)\ndefer cancel()\nvar w0, w1 sync.WaitGroup\nvar mu sync.Mutex\nvar up atomic.Bool\n")
	b.WriteString("q0, q1 := make(chan int), make(chan int)\n_, _, _, _, _, _, _ = sub, &w0, &w1, &mu, &up, q0, q1\n")
	b.WriteString("hup, all := make(chan os.Signal, 1), make(chan os.Signal, 1)\n_, _ = hup, all\n" +
		tp.pick("", "signal.Notify(hup, syscall.SIGHUP)\n") + tp.pick("", "signal.Notify(all, syscall.SIGHUP, os.Interrupt, syscall.SIGTERM)\n"))
	for i := range n {
		fmt.Fprintf(&b, "d%d := make(chan int)\n", i)
	}
	one := func() string { return fmt.Sprintf("<-d%d", tp.n(n)) }
	wait := func() string {
		switch tp.n(10) {
		case 0, 1:
			return one()
		case 2:
			return tp.pick("<-q0", "<-q1")
		case 7:
			return tp.pick("<-hup", "<-all", "select {\ncase <-hup:\ncase "+one()+":\n}", "select {\ncase <-hup:\n"+one()+"\ncase <-ctx.Done():\n}")
		case 8:
			return tp.pick("for s := range all { if s != syscall.SIGHUP { break } }", "if s := <-all; s == syscall.SIGHUP { "+one()+" }",
				"for s := range all { if s == os.Interrupt || s == syscall.SIGTERM { break }; "+tp.pick("", one())+" }")
		case 3:
			return tp.pick("w0.Wait()", "w1.Wait()")
		case 4:
			return tp.pick("for !up.Load() { time.Sleep(time.Millisecond) }", "for sub.Err() == nil { time.Sleep(time.Millisecond) }")
		case 5:
			return "select {\ncase " + one() + ":\ncase " + tp.pick("<-ctx.Done()", "<-q0", one()) + ":\n}"
		case 6:
			return "<-sub.Done()"
		}
		return "<-ctx.Done()"
	}
	do := func() string {
		switch tp.n(6) {
		case 0:
			return "mu.Lock()\n" + wait() + "\nmu.Unlock()"
		case 1:
			return "mu.Lock(); mu.Unlock()"
		case 2:
			return tp.pick("up.Store(true)", "cancel()", "signal.Stop(all)", "signal.Reset(syscall.SIGHUP)", "signal.Ignore(syscall.SIGHUP)")
		}
		return wait()
	}
	for i := range n {
		w := tp.pick("", "w0", "w1", "")
		if w != "" {
			b.WriteString(w + ".Add(1)\n")
		}
		b.WriteString("go func() {\n")
		if w != "" {
			b.WriteString("defer " + w + ".Done()\n")
		}
		fmt.Fprintf(&b, "defer close(d%d)\n", i)
		for range tp.n(3) {
			b.WriteString(do() + "\n")
		}
		if tp.n(5) == 4 {
			b.WriteString("e := make(chan int)\ngo func() {\ndefer close(e)\n" + do() + "\n}()\n" + do() + "\n<-e\n")
		}
		b.WriteString("}()\n")
	}
	shut := []string{"close(q0)", "close(q1)"}
	for range 1 + tp.n(5) {
		if len(shut) > 0 && tp.n(3) == 2 {
			b.WriteString(shut[0] + "\n")
			shut = shut[1:]
			continue
		}
		b.WriteString(do() + "\n")
	}
	return b.String()
}

// program is main's body.
func (tp *tape) program() string {
	if *realEnds {
		return tp.ends()
	}
	tp.at, tp.names, tp.depth = 0, 0, 0
	var b strings.Builder
	set, vars, least := ":=", "var wg sync.WaitGroup\nvar mu sync.Mutex\nvar once sync.Once\n", 0
	if *realOpen {
		set, vars, least = "=", "", 1
	}
	fmt.Fprintf(&b, "a, b, c %s make(chan int%s), make(chan int%s), make(chan int%s)\n", set,
		tp.pick("", ", 1", ", 2"), tp.pick("", ", 1"), tp.pick("", "", ", 1"))
	b.WriteString(vars + "sub, cancel := context.WithCancel(ctx)\ndefer cancel()\n" +
		"_, _, _, _, _, _, _ = a, b, c, sub, &wg, &mu, &once\nk := &keeper{stop: func() {}}\n_ = k\n")
	kind := tp.n(3)
	tp.wide, tp.renew = kind == 1, kind == 2
	if tp.wide {
		b.WriteString(tp.widen())
	} else if tp.renew {
		fmt.Fprintf(&b, "asks, refs, chans := make(chan req%s), make(chan *req%s), make(chan chan int%s)\n_, _, _ = asks, refs, chans\n", tp.pick("", "", ", 1", ", 2"), tp.pick("", ", 1"), tp.pick("", ", 1"))
		b.WriteString("k.open, k.shut = nil, nil\n" +
			tp.pick("", "k.open, k.shut = make(chan int), make(chan int)\n", "k.open, k.shut = make(chan int), make(chan int)\ngo func(x, y chan int) { <-x; close(y) }(k.open, k.shut)\n"))
	}
	for range least + tp.n(4) {
		counted := tp.n(3) > 0
		if counted {
			b.WriteString("wg.Add(1)\n")
		}
		b.WriteString("go func() {\n")
		if counted {
			b.WriteString("defer wg.Done()\n")
		}
		if tp.n(4) == 3 {
			b.WriteString("defer close(" + tp.ch() + ")\n")
		}
		b.WriteString(tp.block(1+tp.n(3)) + "\n}()\n")
	}
	b.WriteString(tp.block(1 + tp.n(3)))
	return b.String()
}

const realHead = `package main

import (
	"context"
	"errors"
	"fmt"
	"io"
	"log"
	"math/rand/v2"
	"os"
	"os/signal"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"golang.org/x/sync/errgroup"
	"golang.org/x/sync/semaphore"
)

var _ = runtime.Goexit
var _ atomic.Bool
var _ = []any{semaphore.NewWeighted, fmt.Sprint, io.Discard, log.New, time.After, rand.IntN, errors.New, os.Args, slices.Contains[[]int], errgroup.WithContext}

type job struct { mu sync.Mutex; n int }

func (j *job) add() { if j.n > 1000 { return }; j.mu.Lock(); defer j.mu.Unlock(); j.n++ }

type box struct { id int; at sync.RWMutex; j *job }

func (b *box) get() *job { b.at.RLock(); defer b.at.RUnlock(); return b.j }
func (b *box) set(j *job) { b.at.Lock(); defer b.at.Unlock(); b.j = j }
func (b *box) count() (n int) { b.at.RLock(); defer b.at.RUnlock(); if j := b.j; j != nil { j.mu.Lock(); n = j.n; j.mu.Unlock() }; return n }

var last box

// for -real.open; main's own hide them otherwise
var (
	a, b, c chan int
	wg      sync.WaitGroup
	mu      sync.Mutex
	once    sync.Once
)

type keeper struct {
	mu   sync.Mutex
	stop context.CancelFunc
	done bool
	c    chan int
	own  chan int
	err  error
	end  func()
	ends []func()
	n    int

	open, shut chan int
}

type guarded struct {
	sync.Mutex
	c chan int
}

func put[T any](c chan<- T, v T) { c <- v }

func first[T any](cs ...<-chan T) T { return <-cs[0] }

type req struct {
	n     int
	reply chan int
}

func (k *keeper) set(c chan int) {
	k.mu.Lock()
	defer k.mu.Unlock()
	k.c = c
}

func (k *keeper) get() chan int {
	k.mu.Lock()
	defer k.mu.Unlock()
	return k.c
}

func (k *keeper) isDone() bool {
	k.mu.Lock()
	defer k.mu.Unlock()
	return k.done
}

type shown struct{ f func() }

func (s shown) String() string { s.f(); return "" }

type written struct{ f func() }

func (w written) Write(p []byte) (int, error) { w.f(); return len(p), nil }

type doer interface{ do() }
type doIt struct{ f func() }
type doNot struct{}

func (d doIt) do() { d.f() }
func (doNot) do()  {}

`

// realStart is how main starts.
const realStart = "ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)\ndefer stop()\n"

// check is what is found of the program with this body.
func check(t *testing.T, body string) string {
	t.Helper()
	dir := program(t, realHead+"func main() {\n"+realStart+body+"\n}\n", standIns)
	v, err := loaded(t, dir).Solve(t.Context(), Limits{Workers: 2, Memory: 1 << 30, Time: 20 * time.Second})
	if err != nil {
		t.Fatalf("%v\n%s", err, body)
	}
	return v.Kind
}

// slowed is body with a random pause before each line that may wait, signal or start something.
func slowed(body string) string {
	src, err := format.Source([]byte(body))
	if err != nil {
		panic(fmt.Sprintf("%v\n%s", err, body))
	}
	var b strings.Builder
	label := false // the line before is one: its loop comes next
	for l := range strings.Lines(string(src)) {
		if s := strings.TrimSpace(l); s != "" && !label && !slices.ContainsFunc([]string{"case ", "default", "}", "var ", "_", "defer "},
			func(pre string) bool { return strings.HasPrefix(s, pre) }) {
			b.WriteString("pause()\n")
		}
		b.WriteString(l)
		label = strings.HasSuffix(strings.TrimSpace(l), ":") && !strings.Contains(l, " ") && !strings.Contains(l, "default")
	}
	return b.String()
}

// realRun runs each program for real and says how one went wrong, "" for none.
func realRun(t *testing.T, progs []*tape) []string {
	t.Helper()
	var b, cases strings.Builder
	b.WriteString(strings.Replace(realHead, "import (", "import (\n\t\"strconv\"", 1))
	b.WriteString("var args int // as many as the run has, which differs\nvar rng *rand.Rand\nvar rngMu sync.Mutex\n\nfunc pause() { rngMu.Lock(); n := rng.IntN(8); rngMu.Unlock(); if n < 4 { time.Sleep(time.Duration(n*n*300) * time.Microsecond) } }\n")
	for i, tp := range progs {
		fmt.Fprintf(&b, "func case%d() {\n%s%s\n}\n", i, realStart, strings.ReplaceAll(slowed(tp.program()), "len(os.Args)", "args"))
		fmt.Fprintf(&cases, "case %d: case%d()\n", i, i)
	}
	b.WriteString("func main() { n, _ := strconv.Atoi(os.Args[1]); s, _ := strconv.ParseUint(os.Args[2], 10, 64); args = 1 + int(s%4); rng = rand.New(rand.NewPCG(s, 0))\nswitch n {\n" + cases.String() + "}\n}\n")
	dir := program(t, b.String(), standIns)
	bin := filepath.Join(dir, "real")
	build := exec.CommandContext(t.Context(), "go", "build", "-o", bin, ".") //nolint:gosec // the test's own directory
	build.Dir = dir
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	how := make([]string, len(progs))
	var wg sync.WaitGroup
	slots := make(chan struct{}, 8)
	for i := range progs {
		wg.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			for run := 0; run < *realRuns && how[i] == ""; run++ {
				how[i] = oneRun(t, bin, i, run)
			}
		})
	}
	wg.Wait()
	return how
}

func oneRun(t *testing.T, bin string, i, run int) string {
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second) // a busy machine is no hang
	defer cancel()
	var out bytes.Buffer
	c := exec.CommandContext(ctx, bin, strconv.Itoa(i), strconv.Itoa(run)) //nolint:gosec // the test's own program
	c.Stderr = &out
	if err := c.Start(); err != nil {
		t.Error(err)
		return ""
	}
	after := time.Duration(4+rand.IntN(12)) * time.Millisecond //nolint:gosec // a pause
	stop := time.AfterFunc(after, func() { _ = c.Process.Signal([]os.Signal{os.Interrupt, syscall.SIGTERM}[run%2]) })
	defer stop.Stop()
	if *realEnds { // these know SIGHUP too
		for range rand.IntN(3) { //nolint:gosec // some of them
			defer time.AfterFunc(after*time.Duration(rand.IntN(100))/100, func() { _ = c.Process.Signal(syscall.SIGHUP) }).Stop() //nolint:gosec // a pause
		}
	}
	err := c.Wait()
	switch {
	case ctx.Err() != nil:
		return "didn't end"
	case strings.Contains(out.String(), "stack overflow"):
		return "" // calls without end: a failure like a nil dereference, not looked for
	case strings.Contains(out.String(), "panic:") || strings.Contains(out.String(), "fatal error:"):
		return "crashed"
	case err != nil && c.ProcessState.ExitCode() >= 0 && (!*realExits || c.ProcessState.ExitCode() != 1):
		return err.Error()
	}
	return "" // a signal before main asked for it ends it too
}

// shrink drops what it can from tp while it stays proven and a run goes wrong.
func shrink(t *testing.T, tp *tape) *tape {
	t.Helper()
	best := &tape{odd: tp.odd, exits: tp.exits, took: tp.took}
	for size, tries := len(best.took)/2, 0; size > 0; size /= 2 {
		for from := 0; from+size <= len(best.took) && tries < 100; from += size {
			next := &tape{odd: tp.odd, exits: tp.exits, took: slices.Concat(best.took[:from], best.took[from+size:])}
			if tries++; len(next.program()) < len(best.program()) && check(t, next.program()) == Proven && realRun(t, []*tape{next})[0] != "" {
				best, from = next, from-size
			}
		}
	}
	return best
}
