# testdata

All of P's tutorials and regression tests, and the TLA+ examples in P, are in
[pogo-testcases](https://github.com/pogo-p/pogo-testcases) ([how to run them](../CONTRIBUTING.md#functional-tests)). Here:

- `known-failures.tsv`: the cases of pogo-testcases that this pogo doesn't get right, and why. `mise run test-functional` fails
  when a run differs from it.
- `pogo/`: what the tests here need.
  - `check/`: checker programs. `scenario/` and `hot-cycle/` are copies of P's ScenarioCoverageBasic and Liveness_5 (MIT, see
    `tutorial/LICENSE.txt`).
  - `differences/`: the examples of [docs/differences](../docs/differences/README.md), which work in pogo and not in P.
  - `lint/`: analyzer fixtures (a GOPATH-style `src/` tree).
  - `mixed/`: small programs that each use much of what verify knows, which a random test changes.
  - `reductions/`: proofs in P that what the searches leave out loses no bug
    ([which](../docs/internals/verify.md#proved-in-p)).
  - `repros/`: small programs that are hard on the solver or the search.
  - `search/`: one-machine programs (puzzles, algorithms) that exercise verify's counterexample search.
  - `tla/`: some of the TLA+ examples in P, for tests of one program (MIT, see its LICENSE.md).
  - `tutorial/`: some of P's tutorials as P ships them, never edited (MIT, see its LICENSE.txt).
  - `verify/`: corrected copies of the P tutorials whose proofs don't hold (MIT, as `tutorial/`), each change marked
    `// pogo:`.
