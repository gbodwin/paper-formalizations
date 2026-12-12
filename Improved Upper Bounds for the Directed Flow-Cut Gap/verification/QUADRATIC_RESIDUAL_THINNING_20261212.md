# A quadratic test for retaining the original budget

Assume at least two vertices, original total W at least one, and a
positive integer horizon multiplier. Write a for the exact factor
at W. Pay for heavy arcs and retain paths for the original threshold
demands as in the capped residual theorem. Let U be the sum of
the reweighted retained arc weights q and M their maximum, with
maximum zero for an empty arc set.

Each retained arc satisfies 2*a*q_e <= 1/10. Thus the capped share
is exactly 2*a*q_e. Use the largest actual share as the cap. If
U exceeds W, the needed inequality becomes

    U - W + M <= 2*a*sum_e q_e^2.

This yields a uniform family at the chosen original-budget horizon,
with marginals at most 40*a times the original arc weights. The
condition uses only the retained total, maximum and square sum.
The unrestricted original-budget horizon remains open.
