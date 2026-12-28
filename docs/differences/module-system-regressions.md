# Three regression programs fail where P expects them to pass

P's regression suite labels Elevator, ElevatorMod and OSR (in Feature5ModuleSystem) as correct, but P's test runner
skips that directory. pogo reports a real unhandled-event bug in each.

- Elevator, ElevatorMod: eOpenDoor is queued before eTimerFired. The timer ignores the stop request, so eTimerFired
  reaches StoppingTimer, which doesn't handle it.
- OSR: written for P 1's push transitions. Under P 2, sStoppingTimerDriver no longer inherits its caller's defer of
  eD0Exit.

**Why:** nothing checks those labels in P. Every other Correct, DynamicError and StaticError program in P's repository
gets P's verdict.
