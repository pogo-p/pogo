# Lifecycle

> Experimental: `pogo explain`, `pogo gen`, the Go `pogo lint` rules and the `lifecycle` keys of `.pogo.yml` may
> change in any release.

pogo reads how a Go program starts and stops from its code. You don't write a spec.

```sh
pogo explain            # what the code does to the outside world (-f json for tools)
pogo gen                # does each process stop? writes the P model it checked
pogo check -x p         # in the main package: check that model again
pogo lint               # ctx and shutdown mistakes
```

## Check how your program stops

`pogo gen [packages]` checks each func main it finds: can the process hang or crash once it is told to stop? It says what it found,
and writes the model it ended with to `p/lifecycle.p` beside func main. A library (no func main) has nothing to check:
write a small main that uses it, and only that use is checked.

```
p/lifecycle.p
BUG  shop.Shutdown: the process never exits (5 states, 100ms); trace: pogo-out/trace-shop.Shutdown.txt
     still waiting: main.go:14 main: <-done
```

It asks two questions:

| Question | A `BUG` means |
|---|---|
| Shutdown | after SIGINT or SIGTERM the process may never exit, or it panics: a channel closed twice or sent on after it is closed, a WaitGroup counter below 0, a `panic` that nothing recovers |
| Workers | main returns while a goroutine still has a call to make that the stop doesn't end (a request, a database write with a context of its own), so the last work may be lost. Only asked when there is such a goroutine |

`gen` starts with a small model and lets `check -x`'s search look at it. When what it finds may only be so because the model leaves
something out, it adds that and looks again. So it does the whole check: run it when your code changes. Big programs can take minutes.

### Reading the result

| It says | Meaning |
|---|---|
| `proven` | every order of the goroutines, timers and the signal was tried, and it always stops |
| `proven within limits` | the same up to the limits it names, such as `more goroutines of one kind at once` |
| `tested, not proven` | the search reached the memory limit. No bug so far |
| `BUG` | it goes wrong. The trace shows how |
| `BUG ... possible:` | it goes wrong if a value turns out as pogo assumed, which it couldn't work out. Read the line it names first |
| `FAIL ... can't tell` | the program does something pogo can't follow, and what comes after isn't checked |

`if what the model's header lists comes to an end`: a proof takes library calls to return. The top of
`p/lifecycle.p` lists the ones that matter. Read that list once.

A bug comes with the Go lines where each goroutine still waits, or the last steps before a crash. The trace file starts with all the
program did up to there:

```
What the program did:
  main.go:10 main: ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGTERM)
  the stop signal comes
  main.go:13 main: <-ctx.Done()

Still waiting:
  main.go:14 main: <-done
```

`main.func1` is the first function literal in `main`.

### The model

Don't edit `p/lifecycle.p`: `//go:generate pogo gen` in the main package writes it again. `pogo check -x p` checks the written model
without reading the Go code, for its tests `Shutdown` (what is sure) and `Possible` (what rests on a value pogo couldn't work out).

A program with goroutines that nobody waits for gets a model for main (`p/main/lifecycle.p`), and one for each other place where
goroutines start. Each part looks at one of them beside main.
`check` ends with one verdict for all: `the whole process: proven, as each of its parts is`.

In CI, `pogo gen --check` writes nothing. It fails on a bug, and when a model is out of date. As long as the program's model stays the
same, `gen` starts where the search that wrote the files ended, so it takes less time and ends with the same files.

With `--format json`, `gen` prints a line for `Shutdown` and one for `Workers`. `verdict` is `proven`, `limited` (proven within limits),
`tested`, `possible`, `bug` or `unknown` (can't tell).

### Where do my own rules go?

Not in `p/lifecycle.p`. It has what can block, stop or crash the program, and leaves out data that doesn't matter for that, so it
can't say "two users never get the same seat". A rule like that needs a model of its own, in another directory:

| You want to know | Model | Who writes it | Your rules |
|---|---|---|---|
| Does my program stop? | `p/lifecycle.p` | `pogo gen` | none: they are built in |
| Can requests, workers or messages break my rule? | your own, such as [seat.p](../examples/p/seat/seat.p) | your AI assistant, or you | in that model: a `spec` for `pogo check`, an [`invariant`](invariants.md) for `pogo verify` |

[Working with pogo](workflow.md) goes from Go code to such a model.

### When the search doesn't finish

`gen` has no time limit, but stops at a memory limit (half of what's free). `-v` shows what each search came to.
Raise it with `--set gen.memory=<MB>`.

### Look into a library

A library's calls are taken to return, so a hang inside one isn't seen. `pogo gen --follow <module>` reads that module's code too: what
main comes to in it, and there only what can wait, or wake or stop another goroutine. Set it in `.pogo.yml`, so that `go generate` and CI
do the same:

```yaml
gen:
  follow: [github.com/scmhub/ibapi]
```

It takes longer, so follow the one library you have doubts about. Its packages made by `protoc` (only `.pb.go` files) are left out: they
hold data.

## Comments you can add

Only needed where the code can't show a fact.

| Comment | Where | Says |
|---|---|---|
| `//pogo:returns <why>` | line above a call or send | it comes back. A wrong one hides the hang |
| `//pogo:left <why>` | line above a `go` | main may return and cut this goroutine off. `Workers` leaves it out |
| `//pogo:entry <method> ...` | line above the call that gives a library an object | the library calls these methods of it by reflection, any time from then on, several at once |
| `//pogo:guard external <why>` | above a call, or a call on the path to it | for `pogo explain`: the other side makes a repeat harmless |

```go
//pogo:returns the buffer holds a whole page
w.In <- row

//pogo:entry SyncSymbol Backfill
w.RegisterActivity(activities)
```

## Lint rules

`pogo lint [--enable=a,b] [--disable=c] [--strict] [packages]` skips generated files. It compiles dependencies, as `go vet` does,
so lint code you would build.

```text
$ pogo lint
nap.go:5:33: warning: time.Sleep ignores ctx (sleep)
    5 | func nap(ctx context.Context) { time.Sleep(1) }
      |                                 ^
  why: a shutdown waits until it is over
  fix: wait for ctx.Done() or a time.Timer in a select
```

| Rule | Flags |
|---|---|
| ctxroot | `context.Background`/`TODO` outside main and tests, unless it is for cleaning up: in a `defer`, or after `<-ctx.Done()`, or for an OpenTelemetry metric's `Add` or `Record` |
| goctx | a `go` statement outside tests that neither passes nor captures a `context.Context`, unless it runs an `http.Server` that the package shuts down, or the function that starts it waits for its `sync.WaitGroup` |
| sleep | `time.Sleep` outside tests (it ignores cancellation) |
| shutdown | `signal.Notify*` outside main; `os.Exit` or `log.Fatal*` outside func main itself, as they skip every `defer` |
| ctxfirst | a `context.Context` parameter that isn't first, unless it follows the receiver in the type of a method expression, such as `(*Client).Get` |
| ctxfield | a `context.Context` stored in a struct |
| replyerr | a reply's error field (`retCode`, `error`, `success`, ...) that is decoded but never read, while its data is |

A function that only func main uses, and not in a `go` statement, counts as main too: `run` in `err := run()`, and what only `run`
uses. For ctxroot it doesn't once there is a ctx that it could be given.

Some warnings show only with `--strict`, or `lint.strict: true` in `.pogo.yml`, because the code may be right for a reason that lint
can't see:

- ctxroot and sleep where the code has no ctx to use: none is in scope, nor an `*http.Request`, which carries one.
- ctxfield, always: work that outlives the call that starts it may need its ctx kept.
- goctx for a goroutine that may end some other way, such as when its connection is closed. Without `--strict` it warns only of an
  endless loop that has no way out: no `return`, `break` or `goto`.
- ctxroot for `context.WithCancel(context.Background())`, and `WithTimeout` or `WithDeadline`: that ctx has an end of its own.

`pogo lint` says how many it left out, and exits 0 when there are no others.

Where a rule is wrong about one line, say so behind it or above it: `//pogo:ignore <rule> <why>`, or several rules with commas between.
Without a reason it silences nothing, and once the rule has no warning there, `pogo lint` asks you to remove it. Together with another
`//pogo:` comment, it goes on top.

```go
//pogo:ignore goctx closing the listener ends it
go s.accept(ln)
```

## Main limits

- `pogo gen` looks at whether a process stops. Whether it writes the right data, or writes it twice, isn't in the model.
- Data races, nil dereferences and other runtime panics aren't looked for. `go test -race` finds races.
- Calls through `reflect` are taken to work, and what they call isn't looked at unless `//pogo:entry` names it. That includes `String` or `MarshalJSON` of a field that `fmt` or `encoding/json` comes to.
- Writes to files and connections are taken to return.
- `pogo explain` knows only a short list of calls. It doesn't follow calls into other libraries, or through
  interfaces into your module's own code.

[How lifecycle works](internals/lifecycle.md) has the model, what `pogo explain` reports and all the limits.
