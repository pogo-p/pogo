# Go code in P

How Go's locks, channels and calls look in a model. Read `pogo skill modeling` first.

## A struct with a mutex

A pool lends out a few connections. In Go:

```go
func (p *Pool) Get() {
	p.mu.Lock()
	defer p.mu.Unlock()
	for p.free == 0 {
		p.returned.Wait() // a sync.Cond
	}
	p.free--
}

func (p *Pool) Put() {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.free++
	p.returned.Signal()
}
```

The struct is a machine, and so is each goroutine. What runs between `Lock` and `Unlock` is one handler of the struct's machine:

```c
event eGet: Caller; // Get, as far as Unlock or Wait
event eGot;         // Get returns
event eWoken;       // Wait returns
event ePut;
event eUsed;        // the caller is done with the connection
event eTaken;       // for the rule: announced, no machine gets it
event eBack;

param size: int;
param callers: int;

machine Pool {
  var free: int;
  var asleep: set[Caller]; // in returned.Wait()
  start state Ready {
    entry { free = size; }
    on eGet do (caller: Caller) {
      if (free == 0) { asleep += (caller); return; }
      free = free - 1;
      send caller, eGot;
    }
    on ePut do {
      var caller: Caller;
      free = free + 1;
      if (sizeof(asleep) > 0) { // Signal wakes any one of them
        caller = choose(asleep);
        asleep -= (caller);
        send caller, eWoken;
      }
    }
  }
}

machine Caller {
  var pool: Pool;
  start state Getting {
    entry (p: Pool) { pool = p; send pool, eGet, this; }
    on eWoken do { send pool, eGet, this; } // the loop around Wait: look again
    on eGot goto Using;
  }
  state Using {
    entry { announce eTaken; send this, eUsed; } // a send to itself: others run while it works
    on eUsed do { announce eBack; send pool, ePut; }
  }
}

spec Limit observes eTaken, eBack {
  var taken: int;
  start state Watching {
    on eTaken do { taken = taken + 1; assert taken <= size, "more connections in use than there are"; }
    on eBack do { taken = taken - 1; }
  }
}

machine Main {
  start state Start {
    entry {
      var pool: Pool;
      var i: int;
      pool = new Pool();
      while (i < callers) { new Caller(pool); i = i + 1; }
    }
  }
}

test param (size in [1, 2], callers in [3]) pool [main=Main]: assert Limit in { Main, Pool, Caller };
```

With `if p.free == 0` in place of `for`, the model's `eWoken` would take a connection without looking, and pogo finds the caller that came
in between.

## The rest

| In Go | In the model |
|---|---|
| a method that returns something | an event to the machine, with `this` in it, and one back. The caller waits for the answer in a state of its own |
| a method that returns nothing | a `send` is enough if the caller then only talks to the same machine, as its messages stay in order. Otherwise wait for an answer |
| `q.done(e); q.retry(e)`, each with the lock | two sends, never one event: others get in between |
| a call without the lock: HTTP, SQL, a callback, `load()` | **two steps**: an event to what is called, and a handler for its answer. Asking and storing in one handler hides what happens in between, and pogo calls the wrong code proven |
| an error from such a call | the work may be done all the same: the answer was late, or got lost. Let the machine do the work and answer with an error |
| `if age > 30*time.Second` | `$`, see [a claim that expires](#a-claim-that-expires) |
| `cond.Broadcast()` | send `eWoken` to all in `asleep`, then empty it. Each looks again: don't hand out the work here, as that settles who is first |
| a shared variable or an atomic | each read and each write is a handler of its own |
| `ch <- v`, `v := <-ch` | a `send` to the machine that receives. Where several receive, or the sender can block, a machine for the channel, with a `seq` and who waits |
| `close(done)`, to wake all | the machine that closes it keeps who waits, and that it is closed: whoever comes later gets the answer at once |
| `select` with `<-ctx.Done()` | `if ($) { ... }` at the wait, with what the code does when ctx ends |
| `wg.Wait()` | count the events that the goroutines send when they end |
| `go f()` | `new F(...)` |
| a panic that `net/http` or a `recover` catches | `if ($) { goto Dead; }` between two steps. What is deferred still runs, the rest doesn't: a map entry or a claim may stay |

Others can run after each `send` and `new`, and while a machine waits for its next event. Between `announce` and the next statement they
can't.

## A claim that expires

"A claim older than 30 seconds is of a request that died." Is it? The owner may only be slow. Tell the two apart, with a test for each:

```c
param slow: bool; // a request may hold its claim for longer than the limit

machine Db {
  var owner: Request;
  var gone: set[Request];
  start state Open {
    on eClaim do (request: Request) {
      if (owner == default(Request) || ((owner in gone || slow) && $)) { // $: the claim is old enough
        owner = request;
        send request, eClaimed, true;
      } else {
        send request, eClaimed, false;
      }
    }
    on eGone do (request: Request) { gone += (request); } // no such call in the code: each request sends it when it ends or dies
  }
}
```

## "In the order in which they were published"

One after the other, for each key. An event is announced when its handler starts, and when it is done for good:

```c
spec InOrder observes eStarts, eDone {
  var next: map[int, int]; // for each key, the id whose turn it is
  start state Watching {
    on eStarts do (e: (key: int, id: int)) {
      if (!(e.key in next)) { next[e.key] = 0; }
      assert e.id == next[e.key], format("event {0} of key {1} isn't the next", e.id, e.key);
    }
    on eDone do (e: (key: int, id: int)) { next[e.key] = e.id + 1; }
  }
}
```

## "Every call that starts after X has returned"

Docs of caches and stores promise this. Announce when a call starts and returns, and keep what was true when it started:

```c
spec NeverStale observes eGetStarts, eGetReturns, eInvalidateReturns {
  var invalidated: int;         // the newest version that was invalidated
  var atLeast: map[Get, int];   // what each Get has to see
  start state Watching {
    on eInvalidateReturns do (version: int) { if (version > invalidated) { invalidated = version; } }
    on eGetStarts do (get: Get) { atLeast[get] = invalidated; }
    on eGetReturns do (r: (get: Get, value: int)) { assert r.value >= atLeast[r.get], "an old value"; }
  }
}
```

## Whole examples

Go code with its model, in pogo's repository:
[an HTTP server](https://github.com/pogo-p/pogo/tree/main/examples/checkout) that charges a card once for each Idempotency-Key,
[an event queue](https://github.com/pogo-p/pogo/tree/main/examples/events) with workers and retries,
[a library](https://github.com/pogo-p/pogo/tree/main/examples/cache), a cache that loads a value once.
