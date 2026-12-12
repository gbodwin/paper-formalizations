# A checked uniform cut family from the graph frame alone

`AutomaticCheckedFamily.solve` accepts just the encoded graph and its
nonnegative rational weights. A malformed frame returns no result.
For every parsed input, `solve_spec` proves that the algorithm returns a
parameter a and a nonempty list L. Write n for the dimension, W for the
original total arc weight and f for efg(n,W). Then

- a ≤ f, and every cut in L separates all original threshold demands.
- Under a uniform draw from L, each edge e has deletion probability at
  most 40 f w(e).
- If n ≤ 1 or W < 1, the result is a = 0 and a singleton list containing
  the empty cut. Otherwise the length is at most
  2 n m · size(ceil(N (2 W + N))) + 1, with N = n² m.

The algorithm has no factor, multiplier, certificate or oracle input.
The parameter it returns can be smaller than the universal exact factor.
The scan uses exhaustive price minimization when the simple-path threshold
fallback has not taken over.

## Why the guard is automatic

For n ≥ 2 and W ≥ 1, let C be the positive original arc count, floored at
one. The chosen multiplier is max(1, ceil(2 W C / (2 W − 1)²)).
Lean proves 1 ≤ m ≤ 2 C ≤ 2 n².

For any positive trial parameter a, reweighting preserves the upper
bound C on positive support. If the reweighted corridor has total at most
W, zero is a valid clipping threshold. Otherwise, for any t ≥ 0, the
clipped quadratic sum is at least t W − C t²/4. This follows by summing
q min(t,q) ≥ t q − t²/4 over just the positive retained weights q.
The excess above W is at most W/(a m). Taking t = (2 a W − 1)/(a C)
therefore suffices when 2 W C ≤ (2 a W − 1)² m. Our choice of m ensures
this for every positive a. The previous completeness theorem converts
the rational witness into acceptance by the executable clipping test.
The proof applies this fact at f, so the scan must succeed by f without
ever computing f.

## Computational scope

`solve_paid` bounds the recorded charges by a fixed polynomial in graph
frame length. It combines both parses, the scan allowance and the
proved multiplier bound. Exhaustive minimization reports a fee of one
per call even though its actual work can be exponential. Computing the
initial total and multiplier, internal search and price maintenance,
conversions and typed output also lack a complete addressed bit-time
accounting. This polynomial concerns the specified charges only.
A dense instance can require a large multiplier under the proved
bound. A vertex-near-linear uniform horizon in general remains open.

The native regression checks malformed input, zero vertices, a one-vertex
loop, an empty two-vertex graph, both multiplier values on unit paths and
all eleven returned cuts for a single unit arc. The path cases use the
threshold fallback and do not test a large exhaustive search.
