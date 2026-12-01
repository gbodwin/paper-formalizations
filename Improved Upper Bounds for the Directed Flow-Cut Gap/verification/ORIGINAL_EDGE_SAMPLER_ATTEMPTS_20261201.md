# Original edge samplers on finite tapes

`RationalOriginalEdgeSampler.cuts` selects a uniform family on the original
rational graph. At total weight one and with at least two vertices it selects at
most `2 * n` quota cuts. For `1 < W` and `n * (W - 1) ≤ 1 / 2` it selects at
most `4 * n + 2` cuts when `2 ≤ n`. The remaining graphs use the checked
residual-budget selector. Every supported cut is valid for the original
threshold demands. `cuts_spec` and `draw_law` bound the marginal for each arc by
`8 * w(e) * efg(n, W)`, with `W` the original graph weight.

`BinaryRandomWordAttempt` and `BinaryRejectionAttempt` retain the work and
read count reached before the first missing bit. The proofs preserve the full
earlier result on completed tapes, including the fee, literal suffix, counters,
and final rejection. The bounds cover any supplied tape, including exhaustion,
in the binary list and instruction model. `MeasuredFamilySampler.draw_eq`
transports the result to family lookup. `draw_paid` bounds the outer work by the
family length and numerical trial budget. `draw_complete_fee` matches that
outer work to the existing fee in any completed result.

`RationalOriginalEdgeSampler.drawWithFee` exposes the reached sampler work
for all branches of the selector. Its value is the same optional graph and
sample as `draw` on every literal tape. The fee covers the array layout and
draw against the chosen family. For weight-one inputs,
`MeasuredUnitBudgetTotalWire.draw_spec` also includes the checked graph
parser, weight test, and quota family preparation. The existing
`MeasuredUnitBudgetWire.draw` continues to report the preparation fee.

The work guarantees are for the defined ledgers. The general sampler bound
is in the chosen family length and excludes graph decoding and family
construction. General efficient exact-factor evaluation, complete addressed
machine bit time, and vertex-near-linear family size at the original factor
for unrestricted dense graphs remain open.
