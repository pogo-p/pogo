# Working with pogo

Write your code as you always do, in any language. Then ask your AI assistant to model it in P and look for concurrency bugs with
pogo. You don't need to know P to start.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/workflow-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/workflow-light.svg" />
  <img src="assets/workflow-dark.svg" width="900" alt="You write code that books a seat. Your assistant models it in P. pogo finds an order of events in which two users get the same seat. Your assistant explains it, you fix the code, the model follows, and pogo finds no order that breaks the rule." />
</picture>

First [install pogo](install.md) and give your assistant the [pogo skill](quick-start.md#let-an-ai-assistant-do-it).

No code yet? Describe the design to your assistant, and start at [step 2](#2-ask-for-a-model).

## 1. Your code

Pick a part where two things can happen at once: requests, workers, retries, messages. This Go function books a seat:

```go
func Book(seat, user string) error {
	owner, err := db.Owner(seat) // SELECT owner FROM seats WHERE id = $1
	if err != nil {
		return err
	}
	if owner != "" {
		return ErrTaken
	}
	return db.SetOwner(seat, user) // UPDATE seats SET owner = $2 WHERE id = $1
}
```

It passes its tests, as they book one seat at a time.

## 2. Ask for a model

> Model `Book` in P, and check with pogo that two users never get the same seat.

Say what must never happen, as here. Your assistant can suggest rules, but you know best what would hurt.

What you get is a small program with the same steps, [seat.p](../examples/p/seat/seat.p):

| In the code | In the model |
|---|---|
| a call of `Book` | a machine `Request`. The test starts two |
| the database | a machine `Database` that answers one query at a time |
| each query | an event to the database, and one back |
| "two users never get the same seat" | a `spec` that watches for a second booking |

### Read the model

pogo checks the model, not your code. If the model leaves out a step, pogo can't find the bug in it. So ask your assistant, or look
yourself:

- Is every call to a database, a queue or another service a step of its own?
- Can everything that runs at the same time in production do so in the test?
- Can calls fail, time out or be repeated, if yours can?
- What was left out, and why doesn't it matter?

[Learn P](learn-p.md) takes 10 minutes and is enough to read one. [Modelling](modelling.md) says what to leave out.

## 3. Check it

Your assistant runs pogo, which tries every order of events:

```text
$ pogo check -x examples/p/seat
BUG  twoUsers: seat.p:45:7: assertion failed: two users booked the same seat
     exhaustive search after 12 schedules, 28 states (0s); trace: pogo-out/trace-twoUsers.txt
```

Under that are the steps that led to it. Your assistant tells you what they mean for your code:

> Both requests read the seat's owner before either saves one. Both see a free seat, and both save. The second replaces the
> first, and both users are told that the seat is theirs.

What pogo says decides what comes next:

| pogo says | So | Do |
|---|---|---|
| `BUG`, and your code can do that | some order of events breaks the rule | fix the code, then the model |
| `BUG`, but your code can't do that | the model is wrong | correct the model |
| `tested, not proven: stopped before the search finished` | there are too many orders to try | [make the model smaller](modelling.md#keep-it-small) |
| `proven` | no order breaks the rule, for this test | break the model on purpose once, to see that the rule works |

## 4. Fix it, and check again

Let the database decide, in one step:

```diff
-	return db.SetOwner(seat, user) // UPDATE seats SET owner = $2 WHERE id = $1
+	saved, err := db.SetOwnerIfFree(seat, user) // the same, with AND owner IS NULL
+	if err == nil && !saved {
+		return ErrTaken
+	}
+	return err
```

> I fixed `Book`. Update the model from the code and check it again.

The model changes in the same two places, the database and what a request does with its answer:

```diff
     on eSetOwner do (request: machine) {
+      if (owner != null) { send request, eOwner, owner; return; }
       owner = request;
```

```diff
     on eSaved goto Booked;
+    on eOwner goto Taken;
```

```text
$ pogo check -x examples/p/seat
ok   twoUsers: no bug in 33 states, 18 schedules (0s); proven: every schedule explored to its end
```

That covers two users. `pogo verify` (experimental) can prove a rule for any number of them. It takes more work, so keep it for the
parts where a rare bug would cost you most: [Invariants](invariants.md).

## Keep the model

Commit the model with the code, in a directory of its own. When the code changes, ask your assistant to update the model from
it. pogo can't tell when the two no longer agree.

## In CI

`pogo check` and `pogo verify` exit 1 on a bug, so the model is checked with every change. For GitHub Actions, as
`.github/workflows/pogo.yml`:

```yaml
name: pogo
on: [push, pull_request]
jobs:
  pogo:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - run: curl -fsSL https://raw.githubusercontent.com/pogo-p/pogo/main/install.sh | sh
      - run: ~/.local/bin/pogo check -x path/to/p
      - run: ~/.local/bin/pogo verify path/to/p # if it has invariants
```

[Tuning](tuning.md#settings-to-copy) has settings that make proofs give the same answer on a slow machine.
