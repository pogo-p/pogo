# Does a Go program stop cleanly? (work in progress)

> **`pogo gen` is a work in progress.** Its commands, comments and output may change in any release, and its answers can be wrong:
>
> - It can miss a hang. It takes a long timer, a command, and a write to a pipe or a connection to end.
> - It can report a hang that can't happen.
> - On a larger program it may not finish.
>
> Tell the user this before you show a result, and check what it says against the code. Don't put it in CI or call a program safe because
> of it. For a rule of their own, a model in P is the way: `pogo skill modeling`.

In the directory of `func main`:

```sh
pogo gen .        # models the program and checks the model; exits 1 on a bug
```

It writes the model to `p/` (never edit it; it can be committed) and traces to `pogo-out/` (to be ignored). Tell the user about both.
After a change to the Go code, run it again.

Answer "does my program stop cleanly?" in one sentence. Then say what goes wrong, step by step, then the fix.

## A bug

```
BUG  shop.Shutdown: the process never exits (13 states, 200ms); trace: pogo-out/trace-shop.Shutdown.txt
     still waiting: main.go:34 main: <-done
     still waiting: main.go:14 main.func1: add := func(n int) { jobs <- n }
```

`still waiting` is where each goroutine is stuck. `main.func1` is the first `func` literal in `main`. The trace file has the way there:

```
What the program did:
  main.go:18 main.func2: for n := 0; ctx.Err() == nil; n++ {
  the stop signal comes
  main.go:33 main: <-ctx.Done()
  main.go:24 main.func3: select { <-ctx.Done() | n := <-jobs }
```

So you would say:

> Your program can hang when it is stopped. The producer checks `ctx.Err()` (line 18) just before the signal comes. The consumer (line 24)
> sees that `ctx` ended and returns. The producer then sends the next job (line 14, called from line 19), and nobody receives any more. So
> `done` is never closed, and `main` waits on line 34 for good. It needs that exact timing, so you may only see it now and then.
> Fix: send in a `select` with `case <-ctx.Done(): return`.

- Open each line before you explain it. A step in a helper has the helper's line: name its caller's too.
- Leave out all that follows "The model's steps".
- Timers may go off at any moment, so don't say how many seconds it takes.
- The way there may need a call to fail, or an `if` to go one way, which the trace doesn't say. Find it, and say when the bug happens.
- pogo stops at the first bug. There may be more behind it.

## What each line means

| pogo prints | Say |
|---|---|
| `<program>.Shutdown` | whether it can hang or crash after the signal |
| `<program>.Workers` | whether `main` can return while a goroutine still has an outside call to make, so its last write may be lost |
| `proven` | every order of the model was tried, and the model always stops. The program should too, but for what's listed above |
| `proven within limits` | the same, except where the line says: only so many goroutines, requests or list elements at once |
| `tested, not proven` | no bug so far, but not everything was tried |
| `BUG ... possible: ...` | wrong **if** a value that pogo couldn't work out turns out so. Read the code, and decide whether it can |
| `FAIL ... can't tell: ...` | not a bug: pogo couldn't follow something, and didn't check what comes after |

Never turn `tested` or `within limits` into "proven" or "safe". The comments at the top of the model say what a proof rests on:
`Taken for granted` lists the library calls taken to return and the loops taken to end, `Left out` what `within limits` means here.
pogo doesn't say how long a stop takes, and doesn't look for data races, nil pointers or an index out of range.

## Fix it with the user

If they only asked what the output means, propose the fix and leave the code alone.

- **A hang** is mostly a send or receive without `case <-ctx.Done()`, a `Wait` for a goroutine that nobody stops, or a request without a
  timeout. **A crash** is mostly a channel closed by two, or while another goroutine may still send: only the last sender closes it.
- **The search doesn't finish**: it stops at half of the free memory. `-v` shows what each search came to, `--set gen.memory=<MB>` raises
  the limit.
- **`//pogo:returns <why>`** above a call says that it comes back. A wrong one hides the hang: read the called code, and tell the user.
- **`//pogo:left <why>`** above a `go` says that main may return without that goroutine.
- **`//pogo:entry <method> ...`** above the call that registers an object names the methods the library calls by reflection. Without
  it they aren't checked.
- **`--follow <module>`** reads a library's code too, for a hang inside it. It takes longer.
- **pogo looks wrong**: say so, and cut the program down to the smallest one that shows it, for an issue.
