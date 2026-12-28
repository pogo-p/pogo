# A premise nothing proves fails the run

`prove A using B` only proves `A` if `B` holds. When no command proves `B`, P lists it under `Remaining Goals` but still
says the compilation succeeded. pogo fails the run and exits 1:

```
FAIL premise B is used but no proof proves it
```

**Why:** `A` isn't proved until `B` is, so the run shouldn't look like a pass.

**What to do:** add a command that proves `B`.

Both tools reject premises that depend on each other in a cycle (`prove a using b; prove b using a`).
