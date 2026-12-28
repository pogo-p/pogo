// P reads a variable next to an operator after the calls on the other side, so this assert compares 1 with 1 and fails.
// pogo reads operands from left to right: 0 and 1. See docs/differences/operand-order.md.
machine Main {
    var n: int;
    fun next(): int { n = n + 1; return n; }
    start state S { entry { assert n != next(); } }
}

test operandOrder [main=Main]: { Main };
