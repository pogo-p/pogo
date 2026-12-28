#!/usr/bin/env bash
# Runs pogo verify built from another commit and from this checkout on the same programs, one at a time, and prints
# verdict, obligations proved, seconds and the largest process's peak memory. Exits 1 when a verdict or proof is lost.
# Usage: scripts/compare-verify.sh [-r rev, default origin/main] [program..., default tutorials that prove quickly]
set -euo pipefail
cd "$(dirname "$0")/.."

rev=origin/main shared=${POGO_TESTCASES:-../pogo-testcases}
while getopts r: o; do case $o in r) rev=$OPTARG ;; *) exit 2 ;; esac; done
shift $((OPTIND - 1))
if [[ $# == 0 ]]; then
  t=$shared/p/Tutorial/Advanced
  [[ -d $t ]] || { echo "no checkout of pogo-testcases (POGO_TESTCASES): $t" >&2; exit 2; }
  set -- "$t"/{1_*,2_*/Single,2_*/Rounds,8_*}/PSrc testdata/pogo/verify/*/PSrc
fi
/usr/bin/time -f %e true 2>/dev/null || { echo "needs GNU time at /usr/bin/time" >&2; exit 2; }

tmp=$(mktemp -d)
trap 'git worktree remove --force "$tmp/src" 2>/dev/null; rm -rf "$tmp"' EXIT
git worktree add -q --detach "$tmp/src" "$rev"
cp internal/smt/bin/cvc5-* "$tmp/src/internal/smt/bin/" 2>/dev/null || true
(cd "$tmp/src" && go build -o "$tmp/old" ./cmd/pogo)
go build -o "$tmp/new" ./cmd/pogo

# defaults that depend on the machine or its load, pinned
cat >"$tmp/pogo.yml" <<'Y'
version: "1"
verify:
  workers: 8
  search-memory: 2048
  solver-memory: 4096
  explore: 300000
Y

# measure BIN PROGRAM: "verdict proved seconds MB"
measure() {
  local wall rss
  timeout 600 /usr/bin/time -f '%e %M' -o "$tmp/time" "$1" verify -f json -c "$tmp/pogo.yml" "$2" >"$tmp/out" 2>"$tmp/err" || true
  read -r wall rss < <(tail -1 "$tmp/time")
  jq -r --arg w "$wall" --argjson m "$((rss / 1024))" '
    [(if .ok then "proved" elif (.counterexamples | length) > 0 then "counterexample" else "unproved" end),
     ([.proofs[]?.proved | length] | add // 0), $w, $m] | join(" ")' "$tmp/out" 2>/dev/null | grep . || echo "error 0 $wall $((rss / 1024))"
}

worse=0
printf '%-62s %-31s %-15s %-17s %s\n' program verdict obligations seconds MB
for p in "$@"; do
  [[ -e $p ]] || { echo "no such program: $p" >&2; exit 2; }
  read -r v1 n1 s1 m1 < <(measure "$tmp/old" "$p")
  read -r v2 n2 s2 m2 < <(measure "$tmp/new" "$p")
  note=
  [[ $v1 == "$v2" && $n1 == "$n2" ]] || note=" <- changed"
  if [[ $v1 == proved && $v2 != proved || $v2 == error && $v1 != error ]] || ((n2 < n1)); then note=" <- lost" worse=1; fi
  name=${p#testdata/} name=${name#"$shared/"}
  printf '%-62s %-31s %-15s %-17s %s%s\n' "${name%/PSrc}" "$v1 -> $v2" "$n1 -> $n2" "$s1 -> $s2" "$m1 -> $m2" "$note"
done
exit $worse
