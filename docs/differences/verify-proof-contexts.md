# Proof constructs only in proof contexts

pogo rejects proof-only expressions in ordinary code: quantifiers, `sent`/`inflight`/`targets`, state and event tests
(`is`), and reading a field through a machine reference. P's verifier accepts them there, but P's checker can't run them.

```
a quantifier only goes in invariants, assertions, assumptions and other proof declarations
```

**Why:** `pogo check` can't run them, and P's runtime has no meaning for them.

They're allowed in invariants, `pure` bodies, axioms, init conditions, `requires`/`ensures`, loop invariants, `assert`
and `assume`.

- Code may call `pure` functions and test a machine's kind (`x is Node`), in `check` and `verify` alike. Testing another
  machine's state (`m is Waiting`) stays proof-only.
- An `assert` with a quantifier loads (P's tutorials use them in specs), but `pogo check` stops on it with "only runs in
  pogo verify". So does a call from code to a `pure` function whose body holds a proof expression.
