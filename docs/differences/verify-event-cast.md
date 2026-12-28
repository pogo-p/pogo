# Casting an event to its kind (`e as eX`)

pogo accepts `(e as eX).field` on an `e: event` in a proof. P's type checker rejects it, so a proof written this way
doesn't load in P.

```p
event ePing: (from: M);
invariant from_m: forall (e: event) :: sent e ==> (e is ePing ==> (e as ePing).from is M);
```

P says `types event and ePing are incomparable`. pogo verifies it ([full program](../../testdata/pogo/differences/event-cast.p)).

**Why:** pogo counts an event kind as a narrower `event` in proofs; P keeps the two types apart.

**To stay compatible with P:** quantify over the kind, as in `forall (e: ePing) :: sent e ==> e.from is M`. Both tools
verify that. Nothing pogo proves differs between the two forms, and either takes as long.
