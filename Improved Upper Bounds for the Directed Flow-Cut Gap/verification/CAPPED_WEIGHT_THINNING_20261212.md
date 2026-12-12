# Capped weight condition for the original-budget edge family

Let a be the exact edge factor at the original budget W and let q be the
weights used by tuned rounding at scale a times the horizon multiplier.
If the total U of q exceeds W, it suffices to bound all the shares
min(1, 2*a*q_e) by b and have

    U - W + b/(2*a) <= sum_e q_e * min(1, 2*a*q_e).

For each nonnegative edge-price vector, this condition supplies a set of
edges to remove that restores the budget and costs at most 4*a times the
q-weighted price. The proof bounds the capped fractional mass lost by
excluding the costly edges, then applies the existing quota-rounding
theorem. When U <= W, the usual budget-respecting rounding suffices.

The resulting uniform family cuts the original threshold demands and has
marginals at most 40*a times the original weights. Its tuned horizon uses
the original budget. The condition uses weighted mass and applies at
multiplier one, subject to the stated inequality. The unrestricted dense
original-budget horizon remains an open guarantee.

A separate Lean arithmetic example with 100 equal weights certifies that
the capped mass test can hold when the earlier count-based sufficient
quota test fails.
