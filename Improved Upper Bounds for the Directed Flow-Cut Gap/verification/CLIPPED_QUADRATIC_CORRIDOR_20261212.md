# Clipped quadratic test at the original budget

Let W be the original weight, a its exact universal factor, and m a
positive integer horizon multiplier. Assume at least two vertices and
W at least one. After paying for heavy arcs, keep a conservative
corridor for the original threshold demands. Let q be the reweighted
corridor and U its total. If U exceeds W, the new test accepts when a
retained reweighted value t satisfies

    U - W + t ≤ 2*a*sum_e q_e*min(t,q_e).

The deletion proof clips each fractional share at 2*a*t. This pays for
restoring the original budget, while the rounding factor of the
reweighted corridor stays at most 5*a. The returned finite list has
the earlier horizon bound, hits every original demand, and has edge
marginals at most 40*a*w_e. The graph-only wrapper computes the exact
original factor with the existing evaluator. The earlier guard is
included by taking t to be the largest retained reweighted value.

The guard tries the retained thresholds directly. A separate theorem
proves that a threshold with rate times strict upper-tail weight at
most one and rate times weak upper-tail weight at least one maximizes
the clipped score. This theorem does not supply an addressed search
implementation. The exact-factor and priced-cut searches still have
exhaustive branches. The unrestricted dense horizon remains open.

The native literal fixture checks the exact unit factor and the paid
cut list. A 62-vertex unit-budget path retains every arc and has
positive excess at multiplier 80. Its clipped test passes and the
largest-weight guard fails. The clipped test still declines at
multiplier one.
