# A machine variable holds its own kind of machine

A proof has to show that what goes into a variable of a machine's type is such a machine. P lets another kind in, without
an error.

```p
machine N { start state S { } }
machine K { start state S { } }
machine M {
    start state S {
        entry {
            var n: N; var k: K;
            n = new N();
            k = n;
            assert k == default(K) || k != n;
        }
    }
}
```

P accepts `k = n` because `N` and `K` may receive the same events, and `k` then holds an `N`: `check` finds that the assert
fails. `verify` says that `the machine taken as K is one (P doesn't check it)` isn't proved at `k = n`. The same goes for
`o as K` and `o to K` with an `o: machine`. It also goes for seqs, sets, maps and tuples (`s as seq[K]`), and for arguments,
results, payloads and what `new` and `goto` pass on.

**Why:** proofs take a `K` variable to hold a `K` or null. Where the program doesn't keep to that, a proof about `K`s says
nothing about it.

**What to do:** if the value is always a `K`, say so in an invariant, such as
`forall (m: M) :: m.o == default(machine) || m.o is K`. For a seq in an `any`, that is
`forall (m: M, i: int) :: 0 <= i && i < sizeof(m.a as seq[K]) ==> (m.a as seq[K])[i] is K`. If it isn't, type the variable
`machine`.
