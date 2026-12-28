# Smaller gaps in P's tools

Each of these works in pogo ([full program](../../testdata/pogo/differences/smaller-gaps.p)). What P says is from commit
[05038c8](https://github.com/p-org/P/tree/05038c898acb9a0e25e6c6d878df3111e883991e).

## P's verifier

P's compiler accepts these, and `p check` runs the first four. Its verifier stops with an internal error, or writes code that its own
solver rejects.

| In your program | P's verifier says |
|---|---|
| a variable of type `seq[int]` | `Not supported type expression ...SequenceType` |
| `m[1][2] = 3;` into a map inside a map | `Not supported assignment expression` |
| `return;` without a value | `Object reference not set to an instance of an object` |
| `m.s == "a"`, a string literal in a comparison | `Arguments to operator '==' must be of the same type` |
| `limit()[1]`, an index into the map that a `pure` function returns | `Field 'POption_integer_Some_Value' does not exist` |

**Why:** its verifier has no case for the first three, and gets the types wrong in the last two.

## What P's parser reads differently

| In your program | P says | For P, write |
|---|---|---|
| `p = (pos=0);`, a tuple with one field | `no viable alternative at input 'pos=0)'` | `(pos=0,)` with a comma, which pogo accepts too |
| `e targets m.next[1]` | `got type: bool, expected: sequence, map`: it reads `(e targets m.next)[1]` | |
| `choose(can, must)` | `missing ')' at ','` | |

**Why:** the last one isn't P. pogo adds a second argument to `choose`, for
[the values picked fairly](../internals/check.md#the-exhaustive-search).

## Proof declarations in `p check`

P's checker doesn't load a file with an `invariant`, `init-condition`, `pure` or `Proof` in it: `"init-condition" keyword is only
supported by PVerifier backend`. In P, a model and its proof are kept in different files, and each has its own project.

`pogo check` loads such a file and leaves the proofs to `pogo verify`, so a model, its tests and its proof can be one file. It does run
the [`pure` functions](../internals/check.md#pure-functions-with-a-body) that your code calls.
