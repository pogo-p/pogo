# A test that puts one machine in another's place

A test can say `Broken -> Server`: in it, `new Server()` makes a `Broken`. `pogo check` runs the test that way. A proof looks at
no test, so in it `new Server()` makes a `Server`, as in P's verifier. pogo warns of each such test:

```p
machine Server { start state S { } }
machine Broken { start state S { } }
machine Client { start state S { entry { var s: Server; s = new Server(); assert s is Server; } } }
Proof { prove default; }
test tcServer [main=Client]: { Client, Server };
test tcBroken [main=Client]: { Client, Broken -> Server };
```

pogo verifies this program, and warns that the proof says nothing of `tcBroken`. There the `assert` fails, and
`pogo check -t tcBroken` finds it.

**Why:** a proof is about the machines as they are written.

**What to do:** check such a test with `pogo check -x`. To prove something of it, write `new Broken()` in a program of its own.
