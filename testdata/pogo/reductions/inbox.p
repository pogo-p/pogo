// What apart.p says of an inbox holds of a sequence where a machine takes the first message that it doesn't defer: one more put in
// behind changes neither which one that is nor, but for itself, what is left.
type tMsg;
pure takes(g: tMsg): bool; // the machine's state doesn't defer it, or its receive waits for it

// The place of the first message to take, if there is one
pure first(q: seq[tMsg]): int;
axiom forall (q: seq[tMsg], i: int) :: 0 <= i && i < sizeof(q) && takes(q[i]) ==>
  0 <= first(q) && first(q) <= i && takes(q[first(q)]);

// Any inbox with one, and one more message
pure inbox(): seq[tMsg];
pure place(): int;
axiom 0 <= place() && place() < sizeof(inbox()) && takes(inbox()[place()]);
pure more(): tMsg;

machine Inbox {
  start state S {
    entry {
      var i: int;
      var after: seq[tMsg]; // with the one more, without the first to take
      var other: seq[tMsg]; // in the other order
      i = first(inbox());
      after = inbox();
      after += (sizeof(after), more());
      assert after[i] == inbox()[i] && first(after) == i;
      after -= (first(after));
      other = inbox();
      other -= (i);
      other += (sizeof(other), more());
      assert after == other;
    }
  }
}

Proof {
  prove default;
}
