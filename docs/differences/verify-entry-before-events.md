# A machine runs its entry before taking another event

In pogo's proofs, a machine takes no event while a `goto` is pending for it, including its start entry. P's verifier
lets it, which P's runtime never does, so true invariants can fail in P.

For example, in SpanTree P lets the root take a neighbour's `eDist` before its entry sets `dist = 0`. That breaks the
`root_zero` invariant in a state that can't happen.

**Why:** pogo follows P's runtime, which runs the entry as part of the `goto`. Ruling out these states is safe because
they're impossible. This also applies to "never receives `e` in `s`" checks.
