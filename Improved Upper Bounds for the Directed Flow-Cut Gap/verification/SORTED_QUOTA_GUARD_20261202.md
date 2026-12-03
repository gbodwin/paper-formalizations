# A sorted test for the local surplus allowance

For nonnegative rational weights w₁, …, wₘ and quota q,
`OptimalQuotaCeiling.reserve_min` proves that the minimum of
`q*t + ∑ max(wᵢ - t, 0)` over nonnegative ceilings t is the sum of the
largest `min(q, m)` weights. The next weight
(or zero if there is none) attains the minimum. This covers ties, zero
weights, an empty input list, and quotas exceeding the list length.

`SortedSurplusGuard.admits_iff` applies the identity to the nonmandatory
arcs of a restricted graph. It keeps the graph-order and total-weight
hypotheses, and it is equivalent to existence of a qualifying ceiling over
all nonnegative rationals. `LocalSpanDraw.checkSorted_of_check` preserves
every acceptance of the existing enumerating guard. On those inputs
`drawSorted_eq_of_check` gives equality of the complete optional draw and
unread tape. `build_spec_sorted` gives original threshold-demand coverage,
`2n` uniform slots and the same `8αw` marginal guarantee for the
new checked class. Label compatibility and the per-block budget still apply.

`BinaryLargestQuota.spec` separately checks the top-quota arithmetic on
lists of bounded-width binary fractions. It counts actual binary comparisons
and additions, with an explicit quadratic list-sort allowance and the
existing width-dependent summation bound. Its exact fixture checks padded
binary numbers, quota zero and a quota above the input length. A second
case exercises the sorted graph guard and preserves the original demanded
cut and unread tape. The binary list bound covers the sorting and summation
stage. Per-graph collection, all addressed-memory operations and the
surrounding full sampler bit-time bound remain separate obligations.
