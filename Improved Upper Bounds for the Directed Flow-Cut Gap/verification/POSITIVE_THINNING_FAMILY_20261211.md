# Tuned thinning with positive-weight support

Let the graph have at least two vertices, original total weight `W ≥ 1`, original factor `a = efg n W`, and positive integer multiplier `m`. The existing horizon `factorScaledEdgeHorizon n m W` depends on these original parameters.

- `graph_rounding_of_thinning_on` proves the price-dependent deletion bound for a specified subset of actual arcs. The proof assumes zero weight on each omitted actual arc and preserves both the weighted price sum and the total mass.
- `edge_uniform_of_positive_thinning_budget` uses `M₊`, the number of positive-weight actual arcs. Assuming `2M₊ + aW ≤ a²mW`, every scheduled cut meets the original demands and each edge marginal is at most `40 a w(e)`.
- `edge_uniform_positive_thinning_adaptive` gives the family at `m = 1 + ⌈2M₊/(a²W)⌉` and `positiveThinningMultiplier_le` bounds this multiplier by `2 + 2M₊/(a²W)`. When `W < 1` the theorem takes empty cuts.
- `edge_uniform_of_retained_thinning_budget` permits using the number of arcs that retain positive weight after reweighting at precision `a m`. This discards original weights at or below the existing cutoff `1/(n(a m + 1))`.

A polylogarithmic multiplier gives a vertex-near-linear horizon in the established parameter regime. The unrestricted dense horizon at the original factor remains open. This change concerns the mathematical family and gives no new executable runtime evidence.
