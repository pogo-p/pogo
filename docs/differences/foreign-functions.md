# Foreign functions don't run

P binds a foreign function (`fun F(...): T;` with no body) to C# or Java code. pogo can't run either.

**Why:** pogo is one Go binary with no .NET or JVM.

**What to do:**

- For `pogo check`, give the function a body in P. It refuses a program with foreign ones (exit 3).
- For `pogo verify`, you need no implementation. It checks the function's `requires` at each call and assumes its
  `ensures` about the result.
