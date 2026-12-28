# `visited` and `old(x)` in a foreach's invariants

pogo adds two names to a `foreach`'s invariants. P rejects both.

- `visited`: the elements the loop has done so far. Once the loop ends, that's all of them.
- `old(x)`: what `x` was when the loop began.

```p
foreach (p in peers)
    invariant forall new (e: eHi) :: forall (q: M) :: e targets q ==> q in visited;
{
    send p, eHi;
}
```

P says `could not find name 'visited'`. pogo proves it ([full program](../../testdata/pogo/differences/visited.p)).

**Why:** without `visited`, a P proof can't say that a loop reached every element.

**To stay compatible with P:** keep your own set of the elements done, and copy `x` before the loop. That covers
everything but "the loop reached every element".

`old(x)` doesn't work in a loop with a `receive` inside.
