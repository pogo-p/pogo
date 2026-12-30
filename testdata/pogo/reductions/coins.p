// `$ && $`, `$ || $` and the like may be tossed as one coin: whatever is built from coins with &&, || and !, each tossed in one place
// of it, some tosses make it true and some make it false.

// Any such expression: its parts from 0 to whole(), each a coin or made of one or two parts before it
pure whole(): int;
pure coin(i: int): bool;
pure not(i: int): bool; // else && or ||
pure and(i: int): bool;
pure left(i: int): int;
pure right(i: int): int;
axiom whole() >= 0 && forall (i: int) :: 0 <= i && i <= whole() && !coin(i) ==>
  0 <= left(i) && left(i) < i && 0 <= right(i) && right(i) < i;

// Either result, and what each part has to be for it: a part is in one place, so nothing else asks it to be the other
pure result(): bool;
pure want(i: int): bool;
axiom want(whole()) == result();
axiom forall (i: int) :: 0 <= i && i <= whole() && !coin(i) ==>
  want(left(i)) == (want(i) != not(i)) && (!not(i) ==> want(right(i)) == want(i));

event eNext;

// Works it out, part by part
machine Expression {
  var i: int;
  var value: map[int, bool];

  start state S {
    entry { send this, eNext; }
    on eNext do {
      if (coin(i)) {
        value[i] = want(i); // the toss
      } else if (not(i)) {
        value[i] = !value[left(i)];
      } else if (and(i)) {
        value[i] = value[left(i)] && value[right(i)];
      } else {
        value[i] = value[left(i)] || value[right(i)];
      }
      if (i == whole()) {
        assert value[i] == result();
      } else {
        i = i + 1;
        send this, eNext;
      }
    }
  }
}

init-condition forall (e: Expression) :: e.i == 0;

invariant sofar: forall (e: Expression, j: int) :: 0 <= j && j < e.i ==> j in e.value && e.value[j] == want(j);
invariant within: forall (e: Expression) :: 0 <= e.i && e.i <= whole();

Proof {
  prove sofar, within;
  prove default using sofar, within;
}
