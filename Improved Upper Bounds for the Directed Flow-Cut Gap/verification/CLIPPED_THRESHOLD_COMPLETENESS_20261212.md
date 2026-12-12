# Completeness of the finite threshold search

Once the total retained weight times the rate is at least one, a
retained value has strict upper-tail weight times the rate at most
one and weak upper-tail weight times the rate at least one. Take the
largest retained value satisfying the second inequality. If its
strict tail exceeded one, the least greater retained value would
also satisfy the second inequality, contradicting maximality.

The existing dominance theorem then shows that this retained value
maximizes the clipped score over all real thresholds. With a
positive factor and original budget at least one, any rational
threshold satisfying the clipped inequality therefore implies
acceptance of the executable sorted guard. The branch already
within budget is immediate.

The search now has a proof that it covers analytic thresholds such
as 2/d, even when that threshold never occurs as a reweighted arc
weight. The existence of a suitable witness is still a separate
condition. The sorted implementation and its counter are unchanged.
