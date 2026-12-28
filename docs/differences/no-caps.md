# No size caps; one statement budget per step

P inherits .NET's limits on stack depth and collection sizes, and a step that never yields hangs it. In pogo only
memory bounds recursion, nesting and collections. A step that runs a million statements without reaching a scheduling
point is reported as an infinite loop.

**Why:** a handler that loops forever without a send, receive or other scheduling point is a bug in the model. Programs
within P's limits behave the same.
