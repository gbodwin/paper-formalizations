# Recorded work for the checked original-input solvers

The collector reserves one previously unused forwarding slot each time it
copies a cell. Lean proves that every proposal has at most as many heap
cells as the input, has one owner entry per copied cell, and preserves the
number of saved frames. The existing collector and fallback are used.
From the actual empty start, the heap and saved stack each have at most
as many records as the supplied instruction allowance. At a positive
collection threshold, every heap address in the reached registers,
saved registers and pair cells is at most the reached heap size.

The bit-addressed lookup and replacement proofs realize those two array
operations through a list scan using binary zero tests and borrow. For
`N` records and an index of at most `B` bits their charge is bounded by
`(N+1)*(12*(B+1)+4)`. The proofs apply this bound to each reached register
from the empty start. They charge record visits and copies as units.

For a heap of size `H` and a saved stack of length `S`, the collector
charges at most `5*H + 6*S + 8` units for address attempts, initialization,
frame visits, cell visits, pair writes, and stack reversal. The validator
charges at most `H + S + 4` units on a proposal of those dimensions.
These counts include failures during the scans. The checked dispatcher
has the exact same run and at most `F*(13*F + 14)` units from the
empty start with instruction allowance `F`.

The terminal reader records list traversal, denominator validation,
literal bit conversion, and result assembly. It returns the same optional
plan for every input heap and traversal allowance. The combined fractional
phase returns the existing plan and admits a polynomial bound in the
length of the serialized fractional input.

Both original-input solvers preserve the full optional result and unread
tape. Their accounting includes the original parsing and line preparation,
the checked fractional phase, the inherited reached rounding modes, and
price selection. The bound is polynomial in the source bit length plus
the numerical confidence exponent, for every source and tape. The cost
model counts array accesses, address operations, and record operations
as units where specified. A width-sensitive addressed-machine
implementation of every such operation and the full original solver
remains a separate bit-time obligation.
