# Learn P in 10 minutes

Enough P to read and write your first programs. The [shop example](quick-start.md#1-write-a-program) has all of the basics on one
screen.

## Machines send each other events

```c
event eOrder: (id: int, size: tSize); // carries a payload
event eStop;                          // carries nothing
```

```c
send kitchen, eOrder, (id = 1, size = SMALL);
send kitchen, eStop;
```

`send` puts the event in the other machine's inbox and goes on at once, without an answer. There are no shared variables: a
machine knows only what it was told.

If you write Go, think of a machine as a goroutine that loops over one channel, its inbox. The channel is never full, so a send never
waits.

## A machine is always in one state

```c
machine Kitchen {
  var done: set[int];

  start state Open {
    entry { ... }                         // on entering the state
    on eOrder do (order: tOrder) { ... }  // when this event is next in the inbox
    on eStop goto Closed;
  }

  state Closed {
    ignore eOrder;
  }
}
```

A machine takes one event at a time and finishes its handler before the next one. Each state says what it does with an event:

| In a state | What happens to the event |
|---|---|
| `on eOrder do { ... }` | it's handled |
| `on eOrder goto Closed;` | the machine changes its state |
| `defer eOrder;` | it stays in the inbox for a later state |
| `ignore eOrder;` | it's dropped |
| nothing | **a bug**: pogo reports that the machine can't handle it |

The last line is useful. It makes you think about the events that arrive when you don't expect them.

## Making machines

```c
kitchen = new Kitchen();
```

`new Shop(bank)` also gives the new machine a value, which its start state takes with `entry (b: Bank) { ... }`.

`this` is the machine itself. Send it along when you want an answer: `send bank, eCharge, (shop = this, order = 1);`

## Types

| Type | Example |
|---|---|
| `int`, `bool`, `string` | `3`, `true`, `"hello"` |
| `enum tSize { SMALL, LARGE }` | `SMALL` |
| a tuple with names | `(id = 1, size = SMALL)` |
| `seq[int]`: a list | `s += (sizeof(s), 5);` adds 5 at the end; `s[0]` is the first |
| `set[int]` | `done += (5);` adds, `done -= (5);` removes, `5 in done` asks |
| `map[tSize, int]` | `price[SMALL] = 3;` |
| a machine | `var bank: Bank;`, or `var m: machine;` for one of any kind |
| `event`, `any` | an event, or a value of any type, to pass to a function |

Give a type a name with `type tOrder = (id: int, size: tSize);`. A variable starts as 0, `false`, empty or `null`; `default(set[int])` gives that value again.

## Code

Much is as you'd expect: `if`, `else`, `while`, `return`, `foreach (id in done) { ... }` and `print`. A few things differ:

- Declare a function's variables at its top, before the first statement: `var i: int;`
- There is no `i++`: write `i = i + 1;`
- `$` is true or false, and `choose(3)` is 0, 1 or 2. **pogo decides**, and tries the different answers.
- A tuple with one field needs a comma at the end: `(client = this,)`

## Rules

`assert` is a rule at one place in the code:

```c
assert charges <= 1, "customer charged twice";
```

A `spec` is a rule over the whole system. It watches events, and can't send any:

```c
spec OneAtATime observes eGranted, eRelease {
  var held: bool;
  start state Watching {
    on eGranted do { assert !held, "two clients hold the lock"; held = true; }
    on eRelease do { held = false; }
  }
}
```

If no event shows what the spec needs, add one and `announce` it: only specs see it.

## Tests

A test names the machine to start with, the specs to watch and all the machines it needs:

```c
test threeClients [main=ThreeClients]:
  assert OneAtATime in { ThreeClients, Server, Client };
```

`ThreeClients` is an ordinary machine that makes the others in its start state.

## In your editor

Any editor that speaks the Language Server Protocol can start `pogo lsp`. It shows errors and warnings while you type, proofs
included, goes to definitions, says what a name is, completes, and lists what a file declares. In Neovim (0.11 or later), put this
in `init.lua`:

```lua
vim.filetype.add({ extension = { p = "p" } })
vim.lsp.config("pogo", { cmd = { "pogo", "lsp" }, filetypes = { "p" }, root_markers = { ".pogo.yml", ".git" } })
vim.lsp.enable("pogo")
```

The files it checks together are those that `run.paths` in `.pogo.yml` names. Without that setting they are what the `.pproj` in a
directory above lists, or else the `.p` files in the same directory.

### VS Code

Add a task that runs pogo. Put this in `.vscode/tasks.json`:

```json
{
  "version": "2.0.0",
  "tasks": [
    {
      "label": "pogo check",
      "type": "shell",
      "command": "pogo",
      "args": ["check", "-x", "${fileDirname}"],
      "group": { "kind": "build", "isDefault": true },
      "problemMatcher": {
        "owner": "pogo",
        "fileLocation": "absolute",
        "pattern": {
          "regexp": "^(?:pogo: |BUG +\\S+ )?(.+?\\.p):(\\d+):(\\d+): (?:(warning): )?(.*)$",
          "file": 1, "line": 2, "column": 3, "severity": 4, "message": 5
        }
      }
    }
  ]
}
```

`Ctrl+Shift+B` (`Cmd+Shift+B` on a Mac) then checks the directory of the open file. Mistakes, warnings and bugs are underlined in
the code and listed under Problems.

**Don't install the `p-language` extension from Open VSX**, which VSCodium and some other builds of VS Code use: in December 2026 it
was a copy uploaded by somebody else, with a Windows program added that P's authors never shipped.

## Next

- Run and break the [examples](../examples/p/README.md).
- [Working with pogo](workflow.md): from your code to a checked model.
- P's own [tutorials](https://p-org.github.io/P/tutsoutline/) and [manual](https://p-org.github.io/P/manualoutline/). pogo runs
  their programs; use it where they say `p check`.
