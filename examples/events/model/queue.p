// The model of queue.go. What the code does while it holds the mutex is one step of the machine Queue.
type tEvent = (account: int, id: int, tries: int);

event ePublish: tEvent;
event eClose;
event eNext: Worker;   // next looks for an event
event eWork: tEvent;   // next returns this one
event eClosed;         // or false
event eChanged;        // or it slept in changed.Wait, and a Broadcast wakes it
event eRetry: tEvent;
event eDone: tEvent;
event eReturned;       // the handler is done with an event

// for the rules
event eHandling: tEvent;
event eHandled: (account: int, last: bool); // last: it succeeded, or was its last try

machine Queue {
  var waiting: seq[tEvent];
  var busy: set[int];
  var closed: bool;
  var asleep: set[Worker];

  start state Open {
    on ePublish do (e: tEvent) { waiting += (sizeof(waiting), e); Broadcast(); }
    on eClose do { closed = true; Broadcast(); }
    on eNext do (worker: Worker) {
      var i: int;
      var e: tEvent;
      while (i < sizeof(waiting)) {
        e = waiting[i];
        if (!(e.account in busy)) {
          waiting -= (i);
          busy += (e.account);
          e.tries = e.tries + 1;
          send worker, eWork, e;
          return;
        }
        i = i + 1;
      }
      if (closed && sizeof(waiting) == 0) { send worker, eClosed; return; }
      asleep += (worker);
    }
    on eRetry do (e: tEvent) { waiting += (0, e); Broadcast(); }
    on eDone do (e: tEvent) { busy -= (e.account); Broadcast(); }
  }

  fun Broadcast() {
    var worker: Worker;
    foreach (worker in asleep) { send worker, eChanged; }
    asleep = default(set[Worker]);
  }
}

machine Worker {
  var queue: Queue;
  var e: tEvent;
  start state Starting {
    entry (q: Queue) { queue = q; goto Looking; }
  }
  state Looking {
    entry { send queue, eNext, this; }
    on eChanged do { send queue, eNext, this; }
    on eWork do (work: tEvent) { e = work; goto Handling; }
    on eClosed goto Stopped;
  }
  state Handling {
    entry { announce eHandling, e; send this, eReturned; } // the handler takes its time: others go on
    on eReturned do {
      var failed: bool;
      failed = $;
      announce eHandled, (account = e.account, last = !failed || e.tries == maxTries);
      if (failed && e.tries < maxTries) { send queue, eRetry, e; }
      send queue, eDone, e;
      goto Looking;
    }
  }
  state Stopped { }
}

// Rule 1: the events of an account are handled one after the other, in order
spec InOrder observes eHandling, eHandled {
  var next: map[int, int];  // the event whose turn it is
  var running: set[int];
  start state Watching {
    on eHandling do (e: tEvent) {
      if (!(e.account in next)) { next[e.account] = 0; }
      assert !(e.account in running), "two events of one account are handled at the same time";
      assert e.id == next[e.account], "an event is handled before an earlier one of its account";
      running += (e.account);
    }
    on eHandled do (h: (account: int, last: bool)) {
      running -= (h.account);
      if (h.last) { next[h.account] = next[h.account] + 1; }
    }
  }
}

// Rule 2: in the end, no event is left
spec NoneLost observes eHandled {
  var left: int;
  start hot state Owing {
    entry { left = accounts * events; }
    on eHandled do (h: (account: int, last: bool)) {
      if (h.last) { left = left - 1; }
      if (left == 0) { goto Done; }
    }
  }
  cold state Done {}
}

param accounts: int;
param events: int; // of each account
param workers: int;
param maxTries: int;

machine Program {
  start state Start {
    entry {
      var queue: Queue;
      var i: int;
      var account: int;
      queue = new Queue();
      while (i < workers) { new Worker(queue); i = i + 1; }
      i = 0;
      while (i < events) {
        account = 0;
        while (account < accounts) {
          send queue, ePublish, (account = account, id = i, tries = 0);
          account = account + 1;
        }
        i = i + 1;
      }
      send queue, eClose;
    }
  }
}

test param (accounts in [1], events in [3], workers in [2], maxTries in [2]) oneAccount [main=Program]:
  assert InOrder, NoneLost in { Program, Queue, Worker };
test param (accounts in [2], events in [2], workers in [2], maxTries in [2]) twoAccounts [main=Program]:
  assert InOrder, NoneLost in { Program, Queue, Worker };
