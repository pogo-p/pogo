# Find mistakes without running anything

```sh
pogo lint path/to/model           # P files
pogo lint ./...                   # Go packages (experimental): ctx and shutdown. The default
pogo lint --strict ./...          # also the Go warnings that are often right as they are
```

It exits 1 on a warning. For Go it compiles the dependencies, as `go vet` does: only run it on code that you would build.

## P files

`pogo check` and `pogo verify` print the same warnings. Each says what to do at the end of its line: an event that the receiver never
handles, a state that is never entered, a handler for an event that nobody sends. Fix them before you trust a "no bug": a state that is
never entered hides what happens there.

## Go code

| Rule | Warns of |
|---|---|
| ctxroot | `context.Background` or `TODO` outside main, tests and cleaning up |
| goctx | a goroutine that no ctx ends |
| sleep | `time.Sleep`, which ignores cancellation |
| shutdown | `signal.Notify` outside main; `os.Exit` or `log.Fatal` outside func main, as they skip every `defer` |
| ctxfirst | a ctx that isn't the first parameter |
| ctxfield | a ctx stored in a struct |
| replyerr | an error field of a reply that is decoded but never read |

For each warning, read the code around it, and decide:

1. **It is right**: show the user what goes wrong (what waits, or what is skipped) and the fix. `why` and `fix` under the warning say it in
   general; say it for their code. Pass the ctx that is in scope; don't make a new one to silence the rule.
2. **The code is right for a reason that lint can't see**: put `//pogo:ignore <rule> <why>` behind the line or above it, with the real
   reason. Without one it silences nothing.
3. **You can't tell**: say so and ask, rather than silence it.

Don't change code only to make lint quiet, and don't fix more than the user asked for.

`--enable=sleep,goctx` runs only those rules, `--disable=ctxfirst` all others.

## Then

lint doesn't try orders of events. For "can these get in each other's way?", `pogo skill modeling`. For "does this program stop on
SIGTERM?", `pogo skill gen`.

More: [the Go rules](https://raw.githubusercontent.com/pogo-p/pogo/main/docs/lifecycle.md).
