#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d) # not a fixed path in /tmp, where another user could plant the programs run below
psp='' pid=''
trap 'kill $psp $pid 2>/dev/null || true; rm -rf "$tmp"' EXIT
go build -o "$tmp/shop" .
(cd fakepsp && go build -o "$tmp/fakepsp" .)
"$tmp/fakepsp" 2>"$tmp/fakepsp.log" & psp=$!
"$tmp/shop" -db "$tmp/shop-demo.db" 2>"$tmp/shop.log" & pid=$!
sleep 0.5
kill -0 $psp $pid || { cat "$tmp"/*.log; exit 1; } # a port in use, say
t() { local b; b=$(mktemp -p "$tmp"); curl -s -o "$b" -w "%{http_code} %{time_total}s" "$@"; echo " $(head -c 120 "$b" | tr "\n" " ")"; cp "$b" "$tmp/body"; }
echo "== 1. one order, card ok"
t -d '{"item":"mug","qty":1,"card":"ok"}' localhost:18085/orders
id=$(sed -n 's/.*order \([A-Z0-9]*\) not.*/\1/p' "$tmp/body")
echo "   then GET: $(t "localhost:18085/orders/$id")"
echo "== 2. order + a GET and a restock sent 0.2s later, concurrently"
t -d '{"item":"tee","qty":1,"card":"ok"}' localhost:18085/orders | sed 's/^/   order:   /' & a=$!
sleep 0.2
t "localhost:18085/orders/$id" | sed 's/^/   GET:     /' & b=$!
t -d '{"item":"mug","n":5}' localhost:18085/admin/restock | sed 's/^/   restock: /' & c=$!
wait $a $b $c; sleep 3.2
echo "== 3. card drop (answer lost), then the reconciler retries it with no timeout"
t -d '{"item":"mug","qty":1,"card":"drop"}' localhost:18085/orders
sleep 14
echo "   GET during the reconciler's retry:"
t "localhost:18085/orders/$id" | sed 's/^/   /'
echo "== 4. SIGTERM"
code=0
s=$(date +%s.%N); kill -TERM $pid; wait $pid || code=$?; echo "   exit $code after $(echo "$(date +%s.%N) - $s" | bc | cut -c1-5)s"
kill -TERM $psp; wait $psp || true
echo "== shop log"; cut -c1-200 "$tmp/shop.log"
echo "== provider log"; cut -c1-200 "$tmp/fakepsp.log"
