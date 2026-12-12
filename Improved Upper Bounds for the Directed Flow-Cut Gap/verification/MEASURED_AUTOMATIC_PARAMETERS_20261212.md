# Binary arithmetic for the graph-only sampler's parameter choice

The [single-parse sampler](AUTOMATIC_BINARY_DRAW_20261212.md) now has a
variant that pays for computing the mass guard and the sufficient
multiplier. On a parsed graph let W be the sum of weights of actual
arcs, and let C be the number of positive-weight arcs clamped below by
one. Each stored weight on a missing arc contributes zero.

* `MeasuredAutomaticMass.compute` pairs the actual weight row with its
  reciprocal row. The two sums give W and the positive count because
  the product is one on a positive arc and zero otherwise. A binary
  comparison implements the clamp. The two output pairs have bounded
  unreduced fields even on padded inputs.
* `MeasuredAutomaticMultiplier.run` compares one to W and evaluates
  max(1, ceil(2WC / (2W−1)²)). The arithmetic uses nonnegative
  subtraction and sends division by zero to zero. This agrees with
  the specification for every input. When W < 1 or n < 2 the scan
  discards this multiplier and returns the single empty cut. The
  parameter pass is still charged. A malformed input skips it.
* `MeasuredAutomaticScan.solve_eq` and `MeasuredAutomaticDraw.draw_charge`
  identify the precise additional charge. The pass runs once in the
  draw. The function `parameterCharge` in the specification describes
  that cost separately. The budget theorem uses a fixed polynomial
  of the literal frame length. Calling `bitsNeeded` separately runs
  the constructor again.
* `draw_eq` identifies the optional output for every frame and tape.
  On parsed graphs a sufficient tape gives an original-demand cut
  with the exact unread suffix. On the specified fair tape the
  marginal is at most 80 efg(n,W) w(e), including the default.

These are measured binary rational operations on raw numerator and
denominator pairs with explicit conversions. The charge does not
establish complete machine bit time. Host comparisons and control,
data structures, rational interfaces and exhaustive proposal search
still need a full accounting. The factor scan finds a sufficient
parameter at most efg(n,W). It does not compute that exact optimum.

The native fixture checks padded fractions, absent and zero-weight
arcs, dimensions zero and one, several multipliers, the full output
and added fee on ordinary and default draws, a subunit graph, a
short tape and a malformed frame.
