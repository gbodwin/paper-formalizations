# Narrow critical budget windows for uniform edge families

For positive precision `k`, drop edge weights at most `1/(n(k+1))`
and multiply the others by `1 + 1/k`. Every original threshold demand
survives. The positive floor is `1/(nk)` and the total grows by a factor
of at most `1 + 1/k`.

For `n ≥ 2` and original total `W ≥ 1`, if the exact factor at
`(1+1/k)W` exceeds twice the original factor, the two values straddle
a power of two. Its factor threshold `B` is the infimum of budgets
at which the factor reaches that power. The original `W` lies in
`[B/(1+1/k), B]`. At most `⌊log₂(n−1)⌋` such windows suffice,
and the proof applies whether the threshold is attained or approached
from above. Only attained levels can witness an exceptional input. For
those witnesses, `B ≥ W ≥ 1`, so the endpoint ratio is `1 + 1/k`.

For `n ≥ 2`, every weight outside those windows has a uniform family
within the horizon at `nk`. Every member cuts the original demands.
Each edge marginal is at most 16 times the original factor times its
weight. If the original total is below one, the empty cut already
suffices. Choosing logarithmic precision keeps the horizon near-linear
in `n` up to logarithmic factors and narrows the windows.

The proof gives a condition on the exact factor at the original weight.
It leaves computation of the threshold endpoints and the unrestricted
dense case inside the windows open.
