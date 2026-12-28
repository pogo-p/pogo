event tick;
event done;

machine Main {
    start state S {
        entry { var c: machine; c = new Counter(); new Flag(c); }
    }
}

machine Flag {
    start state S { entry (c: machine) { send c, done; } }
}

// The bug needs Flag to stay off the scheduler while Counter takes 50 steps.
machine Counter {
    var n: int;
    start state Counting {
        entry { send this, tick; }
        on tick do {
            n = n + 1;
            assert n < 50, "counted to 50 before done";
            send this, tick;
        }
        on done goto Done;
    }
    state Done { ignore tick; }
}
