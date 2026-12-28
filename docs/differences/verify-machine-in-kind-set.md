# A machine looked up in a set of one kind, in proofs

pogo lets a proof say that every member of a `set[Car]` is a Car. P can't: `in` needs a Car there, so this is a type
error, and `forall (c: Car)` can't state it.

```p
invariant cars_are_cars: forall (h: Hall, m: machine) :: m in h.cars ==> m is Car;
```

In proof contexts (invariants, init conditions, axioms, pure bodies, contracts, loop invariants, assert, assume), pogo
accepts `m in s` and `m in mp` for `m: machine`, `s: set[T]`, `mp: map[T, _]` and a machine kind `T`. In code it stays a
type error.

**Why:** proofs need this fact. A send to a member of `cars` only keeps "eGo targets Cars" if the members are Cars.

**You have to prove it.** pogo doesn't assume members' kind from the set's type: a `set[Car]` the proof doesn't
constrain may hold any machine. An init condition such as `h.cars == default(set[Car])` starts the induction.
