# Tail-recursive work accounting for the checked dispatcher

The measured driver retains the result, exact event order, unread source and record charge on every program, threshold, state and fuel input. Its compiled implementation now carries the running charge in a tail-recursive loop. Lean proves equality of the complete result pair, and a checked compiler simplification selects that implementation.

The diagnostic nonempty original-edge run at the parent commit stopped when the Lean interpreter detected deep recursion. Its stack trace contained the recursive measured driver. A separate stress fixture exhausts two million instructions, checking the final counter, empty event list, heap and stack, unchanged input and exact four-million-unit charge. The nonempty source-to-cut execution has its own evidence. [Stress fixture](CheckedTailMeasuredSmoke.lean)
