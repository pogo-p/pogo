---
name: pogo
description: Finds concurrency bugs with pogo, by modelling code of any language in P, checking the model or proving it, and explains the results. Use for race conditions, double processing, lost updates and other bugs that depend on the order of events; to check a design before it is written; for .p files; for what pogo prints (BUG, COUNTEREXAMPLE, "proven"); and for whether a Go program stops on SIGTERM (experimental).
---

# pogo

pogo looks for an order of events in which a program goes wrong. Run it, and tell the user what the result says about **their** code,
with their functions and line numbers. They may never have seen pogo or P.

Run `pogo version` first. If it isn't installed, ask before you install it: https://github.com/pogo-p/pogo#quick-start

pogo has the instructions for each task. Print those you need, and follow them:

| The user wants to know | Run |
|---|---|
| Can requests, workers or messages get in each other's way? Is this design right? Why does this go wrong now and then? | `pogo skill modeling`, for Go code `pogo skill go` too, then `pogo skill check`. **Start here if you aren't sure** |
| Why does `pogo check` report a bug in this model, and what fixes it? | `pogo skill check`, no other |
| A proof for any number of them | `pogo skill verify`, once `pogo check -x` finds nothing. It is experimental and slow: only if they ask for it |
| Are there mistakes in these .p files, or in how this Go code uses `context.Context`? | `pogo skill lint` |
| Does this Go program stop on SIGTERM or Ctrl-C? | `pogo skill gen`, a work in progress that writes its own model. Only for this question |

Go by the question, not by the language of the code. If `pogo skill` is an unknown command, this pogo is too old for it: ask the user to
update it.

## Tell the user

- What goes wrong, as a story in the words of their code, then the fix. Not the trace.
- What was checked: a model, not the code itself. Say what the model leaves out, and how many of each it ran.
- `proven` is for one test with its number of machines, `verified` for any number. "No bug" from random schedules is neither.
- Only change their code if they asked for that. After a fix, update the model from the code and check again.
- Never weaken a rule to make it pass without asking.
