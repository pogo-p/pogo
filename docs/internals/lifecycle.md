# How lifecycle works

Details behind [pogo explain, pogo gen and the lint rules](../lifecycle.md). You don't need them to use it.

## pogo gen

`pogo gen` translates the program's Go code to P, step by step, and searches every order in which its goroutines can take turns.
There is no list of patterns it knows: a wait is found because the code that waits is in the model.

- **The runtime.** `internal/lifecycle/gen/core.p` is what Go does, written in P: goroutines with their calls and deferred calls,
  panics, channels, `select`, and a heap of numbered objects. One machine, `Run`, holds it all and picks who goes next.
- **The program.** Each function is translated from its SSA form. The steps are in `fun exec` and what they wait for in `fun look`,
  with the Go line beside each.
- **The standard library.** `sync`, `context`, `time`, `os/signal`, `net/http`, `io` and others have short Go versions in
  `internal/lifecycle/gen/lib`, translated like the program's own code. A method they lack is known to return: a test compares them
  with the real packages.
- **Other libraries** aren't translated. See what is taken for granted, below.

### Only what matters

A model of the whole program would have too many states, so `gen` keeps what the question needs:

- **Code** that can't wait, change what others wait for, or crash is left out, with the data only it uses.
- **Data starts out forgotten.** A forgotten number or string may be anything. When a failure rests on one, that one is brought
  back and the search starts again. A failure that rests on nothing forgotten is real.
- **Goroutines in parts.** The model of `main` has the goroutines whose end somebody waits for. The others end as soon as they start there.
  For each place that starts such goroutines there is another model, a part, with main and that goroutine for real. If something in a part
  can tell that a goroutine was left out, by a channel, a lock or a variable it uses, that goroutine comes into the model, and the search
  starts again.
- **States that differ in nothing** anyone can notice count once: objects are numbered in the order the goroutines come to them.
- **What is brought back** depends on the failure a search comes to first, so two may end with other models of one program. The line
  `//pogo:search` in each file has what its search ended with. The next one starts there if it gives the same models.

Each part is searched twice. `Shutdown` follows only what is sure, and what it finds is a `BUG`. `Possible` goes both ways where the
model doesn't know, and is what a proof needs. A program is proven when every part is.

A hang needs no deadlock: when goroutines still go round loops at the end, `gen` checks whether each loop can be left.

### What is taken for granted

- **What comes from outside** (input, the time, an error, when the signal comes) turns out every way, each time it is asked.
  A loop that only the outside can end is taken to end: the header lists it. Not so a loop that looks whether to stop (at a context, a
  channel, what another goroutine sets) but goes round without that look when a call fails or brings nothing: that may be so for ever,
  and is `possible`. The call then fails the same way each time.
- **A library's variable** holds anything, nil too, until the program sets it. Go's own that point to something (`http.DefaultClient`) aren't nil.
- **A library call returns**, given a context at the latest when that ends. The header lists the calls that may wait
  for a file, the network or another process. Calls known to wait, such as a request without a timeout or a read of stdin, do wait.
- **A request's client goes** some time, which ends its context, and `Server.Shutdown` without a limit returns once the handlers have. The
  header lists both.
- **A library that is given a function or an object** may call it at any time, from the call on, any number of times, and a later call of
  that library may wait for it: by name, by a function value, in a `sync.Once`, `go` or `defer` (when the function ends). Of an object, those
  methods that need no type of the program's, as it can't call the others without reflection: `//pogo:entry` names them. A context it
  gives them ends some time.
- **A library that is followed** (`gen.follow`) is read like the program's own code, and nothing of it is taken for granted. The modules it
  uses in turn are libraries as before, and so are its packages of only `.pb.go` files: thousands of methods that no one waits in, all given
  to the protobuf library.
- **A library that has a channel**, its own or one it was given, may send, receive or close at any time. A wait for such a channel is taken
  to end some time (the header lists it), a loop over all it brings isn't. When the program closes one that a library was given, or gives a
  library a lock, that can't be followed: `can't tell`.
- **Data that isn't guarded** is read and written step by step, so other goroutines may come in between. What a data race does beyond
  that isn't in the model.
- **Out of scope**: what Go's runtime panics on (a nil map or pointer, an index out of range, a division by zero, a failed type
  assertion, maps written by two goroutines at once), reflection, recursion without end, memory running out, and how long anything takes.
- After `signal.Ignore(SIGINT)`, only SIGTERM stops the process.

### Limits

Where a program goes past one, the verdict is `proven within limits` and names it:

- 2 goroutines of one kind at once, where the number of rounds isn't known; 2 requests at once to a server. A small search is done
  again with 8, which counts if it soon comes to an end
- 2 values in a buffer of unknown or larger size, 12 elements in a list
- 2 different map keys from outside, 6 entries of a map whose keys are pointers
- goroutines that start one another 8 deep

`check -x` on the written files tells the same by scenarios: `SomeRounds` for a limit, `Guessed` for schedules of `Shutdown` that came to
something not known (`Possible` follows those), and `Assumed` where the header lists calls. A `can't tell` fails `Possible`.

The files are for these tests only: a rule of yours beside them may need what they leave out, so `check` never calls it proven
(`//pogo:reduced`).

### Workers

A goroutine may still be at work when `main` returns, and its work is then cut off. A second model asks for that: calls of other
modules or `database/sql` that take a context, or requests, count as work when the stop doesn't end their context. Closing something isn't
work, nor is OpenTelemetry, nor a goroutine marked [`//pogo:left`](../lifecycle.md#comments-you-can-add).

## pogo explain

From func main (the process: its startup and shutdown) or, in a library, from each type with a `Run(ctx, ...)` method,
pogo follows every call path through the module's own code to the calls that leave the process:

- **effect**: something the outside world sees (`(*sql.Tx).Commit`, `(*sql.DB).ExecContext`, an HTTP request other
  than GET or HEAD, `os.Rename`, `os.WriteFile`);
- **call**: an outside call whose answer the code depends on (an HTTP GET).

For each, along every path that reaches it (`via`):

| Field | Read from |
|---|---|
| ctx | where the call's ctx comes from: `signal.NotifyContext` and the signals it names, `WithTimeout`/`WithDeadline` and their argument, `WithoutCancel` (detached: a stop no longer reaches it), an `http.Server`'s `BaseContext`, a request's ctx; for a commit, the ctx its transaction began with |
| loop | the loops on the path that repeat the call (polling, retries) |
| holds | what each function on the path holds while the call runs: an open transaction or `Conn` (a database connection; with `_txlock=immediate`, SQLite's write lock), a locked `sync.Mutex`/`RWMutex`; with one open connection, who else waits for it |
| checks | `ctx.Err()` checks that run before the call on every path in its function |
| guard | what stops an effect repeating (below) |
| fails | how the call can fail (a fixed list per call) |
| handles | what the code does with the answer (status checks) |

```
main  at main.go:161
  effect (*sql.Tx).Commit  main.go:158
    via      main → run → (*api).Run → (*api).transfer (method value) → (*api).apply
      ctx    context.Background → signal.NotifyContext: cancelled on SIGINT, SIGTERM → WithoutCancel: detached,
             a stop no longer reaches it → request ctx (http.Server BaseContext) → WithTimeout from field
             writeTimeout → BeginTx: a done ctx rolls the tx back
    checks   ctx.Err() at line 122, ctx.Err() at line 155
    guard    external: insert on conflict (key) do nothing skips a key already there, in the same transaction
```

Under each root, `shares` describes the database: where it is opened, its connection limit (`SetMaxOpenConns`),
whether BEGIN takes the write lock, and every function that takes a connection, reads included.

### Guards

An effect's guard starts as `none` (it may repeat), which never claims too much. pogo raises it only on a pattern it
can check in the code:

| Guard | When |
|---|---|
| external | the commit's transaction first inserts with `on conflict ... do nothing` (or `insert or ignore`); a statement that skips what is already there (`create ... if not exists`, `insert or ignore`) |
| none | anything else |

What happens on the other side of a call (a server that drops a repeated request) is a claim pogo can't check. Say
so above the call, or above a call on the path to it; it applies to that path only:

```go
//pogo:guard external the broker answers 409 to a repeated ack and changes nothing
return r.ack(actx, m)
```

### Which code is the root

`lifecycle` in `.pogo.yml`: `auto` (default) starts from func main where a package has one and from `Run` methods
otherwise; `on` always from func main (an error without one); `off` always from `Run` methods.

## Limits

- `pogo gen` may say `possible` on correct code where it doesn't follow a number: `len` or `cap` of a channel, a sum over many rounds, a float,
  how many parts `strings.Split` gives.
- A library that was given a function in one place may call it from another call to the same object: a `possible` on correct code.
- `fails` is fixed text per call, not derived from the code.
- `holds` sees a resource acquired and released in one function; one handed to another function and released
  there shows as held until the end. The database facts are program-wide: with two `sql.Open` calls, pogo doesn't
  tell which one a transaction comes from.
- What a service on the other end does (calls back into the process, dedupes repeats) isn't in the code; only
  `//pogo:guard` says so today.
