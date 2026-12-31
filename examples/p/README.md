# P examples

Small P programs to read, run and break. Each directory is one program.

| Example | What it shows | Explained in |
|---|---|---|
| [shop](shop/shop.p) | a rare bug that charges a customer twice | [Quick start](../../docs/quick-start.md) |
| [seat](seat/seat.p) | the model of a Go function in which two users can book the same seat | [Working with pogo](../../docs/workflow.md) |
| [lock](lock/lock.p) | one lock and many clients, with a [test](lock/test.p) and a [proof](lock/proof.p) | [Invariants](../../docs/invariants.md) |
| [payment](payment/payment.p) | messages that get lost or repeated, a timeout and a crash | [Modelling](../../docs/modelling.md) |

```sh
pogo check -x examples/p/lock     # tries every order for three clients
pogo verify examples/p/lock       # proves it for any number of clients (experimental)
pogo check -x examples/p/payment
```

`shop` and `seat` have their bugs on purpose. The other two pass: break them and see what pogo says.
