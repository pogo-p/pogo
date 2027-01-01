# Examples

## Go code with its model in P

Small programs of three common kinds. Each has its model in `model/`, as [Working with pogo](../docs/workflow.md) describes: written from the
code by hand, and checked with `pogo check -x`. Small models to learn P from are in [p](p/README.md).

| Example | What it is | The rule |
|---|---|---|
| [checkout](checkout/main.go) | an HTTP server that charges a card at a payment provider, with a claim in SQLite for each Idempotency-Key ([model](checkout/model/checkout.p)) | a customer pays once for each key |
| [events](events/queue.go) | an event queue with a mutex, a `sync.Cond`, several workers and retries ([model](events/model/queue.p)) | the events of an account are handled one after the other, in order, and none is lost |
| [cache](cache/cache.go) | a library: a cache where calls for the same key share one load ([model](cache/model/cache.p)) | a `Get` that starts after `Invalidate` has returned never gets the old value |

```sh
pogo check -x examples/events/model
```

All three are proven for a few requests, workers or calls. Each has a few lines that the rule rests on. Without them, a test that makes one
call after the other still passes, and pogo finds the order that goes wrong. Try it in the code and the model:

| Example | Take out | What goes wrong |
|---|---|---|
| checkout | the key in the request to the provider | the provider takes the money and its answer gets lost. The client tries again and pays twice |
| events | the order of `retry` and `done` in `work`: free the account first | another worker takes the account's next event before the failed one is back |
| cache | `delete(c.loading, key)` in `Invalidate`, or the `if` in `loaded` | a load that read the old value answers a later `Get`, or fills the cache after `Invalidate` |

## Go programs for pogo gen

Sample Go programs for `pogo explain` and `pogo gen`, each its own module (ledger and relay use modernc.org/sqlite). Each does its
own graceful shutdown in main: `signal.NotifyContext`, then stop in reverse start order.

```sh
bin=$(mktemp -d) && go build -o "$bin/pogo" ../cmd/pogo
cd ledger && "$bin/pogo" explain        # likewise fetcher, relay; -f json for JSON
"$bin/pogo" gen                         # does it stop? writes p/lifecycle.p, which git ignores here
"$bin/pogo" lint ./...
```

| Example | What it does | Port |
|---|---|---|
| idle | waits for SIGINT or SIGTERM in a ticker loop and exits: the smallest of them | - |
| ledger | POST /transfers: one SQLite transaction per request, bounded by the request ctx; Idempotency-Key makes retries apply once | 18080 |
| fetcher | polls a fake flaky upstream (500, 429 Retry-After, truncated body, hang, HTML 200, stale, 404) with per-attempt timeouts and bounded retries; publishes the last good quote atomically | 18081 |
| relay | leases messages from a fake queue, writes each to SQLite keyed by id, then acks; the queue drops some ack responses and redelivers expired leases | 18082 |
| shop | orders, order lookup, payment webhook, restock and a background reconciler sharing one SQLite connection; the charge to a fake payment provider runs inside a write transaction, and the provider confirms by webhook before answering. Authentication is left out on purpose: a real shop checks the webhook's signature and who may restock. The fake provider (`shop/fakepsp`) is its own module, out of pogo's sight like a real one. `./demo.sh` shows the stalls | 18085, 18086 |

relay's ack carries the one `//pogo:guard` comment: the broker's dedupe of a repeated ack happens on its side.

```sh
curl -H 'Idempotency-Key: k1' -d '{"src":"alice","dst":"bob","amount":300}' localhost:18080/transfers
```
