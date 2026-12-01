# An exact half-budget cutoff for the universal edge factor

Let `B` be a budget and `k > 0` an integer with `efg(n,B) ≤ k`. If `Bk ≥ n(n−1)`, the theorem `efg_le_of_budget_mul_bound` gives `efg(n,W) ≤ k` for every budget `W`. First cap nonloop weights at one and give the loops weight zero. Select all edges of weight at least `1/k` and solve the residual problem, whose total is at most `B`. The two cut parts use disjoint contributions to the weighted objective.

The four-vertex lower bound gives `efg(n,B) ≥ 2` at `B = n(n−1)/2` when `n ≥ 4`. Applying the budget theorem with the exact factor there and using monotonicity proves stabilization. The compiler uses the half-budget cap in the generic branch and retains the exact universal value over real weights and costs. The remaining enumeration is exhaustive. The executable fixture checks the rational cutoff at and around its boundary and confirms the small-vertex closed cases.

For a nonempty input with original total `W` and positive original factor `α`, let `c` be a positive integer with `Wcα ≥ n(n−1)`. The family uses the existing vertex-near-linear horizon, hits the original threshold demands, and has deletion marginals at most `8cα w(e)`. The same conclusion holds within this budget range when clipping increases the total. The unrestricted original-factor dense case remains open.
