# Runtime failures are proof obligations

P's runtime stops a run on a `send` to null, a missing map key, an index out of range, `choose` from nothing and the
like. P's verifier checks none of these, so a program it proves can still fail in `pogo check`. pogo's proof must rule
them out too.

```p
send m, e;   // pogo must prove m isn't null
```

**Why:** P's verifier treats null as possibly a real machine, and drops a run that does `choose` on an empty set.

**What to do:** add invariants saying send targets and machines in payloads aren't null. For a variable of a machine
kind, write `n is Node`: P rejects `n != null` there, and null isn't a `Node`. You need the lemma once: if one `prove`
command whose goals all hold rules out a failure, that covers every command.

Some of P's tutorials verify only through this gap: see [tutorial-verdicts](tutorial-verdicts.md).
