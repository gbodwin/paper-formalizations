# A graph-only sampler with measured binary price updates

`AutomaticBinaryDraw.draw` reads the graph frame once. It shares the
decoded graph across the original parameter scan, replacing each trial
with the [binary price trial](MEASURED_BINARY_CORRIDOR_TRIAL_20261212.md).
The retained rows use unreduced natural numerator and denominator pairs.
The arithmetic operators encode operands and decode results around the
measured binary computations. They do not keep persistent bit lists.
The proposal interface still recovers exact host rationals.

`AutomaticBinaryScan.solve_value` proves the same optional parameter
and entire cut list on every frame, including malformed input.
`draw_eq` proves the identical optional output bits on every frame
and tape, including short tapes. On every parsed graph and sufficiently
long tape, `draw_enough` proves that the recorded cut uses actual arcs,
separates the original demands and leaves the exact unread suffix.
For the exact budget of fair bits, `fair_marginal` bounds the decoded
deletion probability by 80 efg(n,W) w(e), including the default.

`draw_paid` gives a fixed polynomial in the frame length for the
recorded charges including the price operations through all reached
attempts. The proof uses the automatic multiplier bound, planned round
count and stored field bounds. An early refusal stops further price
operations in that trial. Host control and unwinding remain separate.

The exponent bounds and charge polynomial do not account for the
complete physical run. The initial multiplier calculation, structural
work, host rational interfaces and the actual exhaustive proposal search
still need a full accounting. Calling `bitsNeeded` separately builds
the family again. A general vertex-near-linear horizon remains open.

The direct regression compares all output bits on first-try and
default-selected unit-arc draws and checks their increased recorded
charges. It also checks a zero-dimensional mask and suffix, short-tape
refusal for the unit arc, and malformed input.
