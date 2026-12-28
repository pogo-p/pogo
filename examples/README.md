# Examples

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
