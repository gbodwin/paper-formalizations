# Price-dependent deletion at the original edge factor

Let `W` be the total edge weight, `a = efg(n,W)` and `M` the number of actual arcs. For `n ≥ 2`, `W ≥ 1` and a positive integer multiplier `m`, Lean proves that `2M + aW ≤ a²mW` suffices for the original-demand uniform family at `factorScaledEdgeHorizon n m W`. Its marginal is at most `40 a w(e)` for each original arc. The construction has vertex-near-linear size when `m` is polylogarithmic.

For each price vector, `AffordableQuotaThinning.exists_deletion` selects enough arc weight to reach the original budget. The fractional selection uses affordable positive-weight arcs, and the Cauchy–Schwarz mass estimate bounds the amount that can be selected. `FractionalQuotaRounding.round` sorts by price per unit weight and rounds the single boundary item upward. The deletion costs at most four times the original factor times the fractional objective at rate `2a`. `graph_rounding_of_thinning` then uses the original factor in the residual graph and includes the selected arcs in the lifted cut. All original threshold paths are covered.

`edge_uniform_thinning_adaptive` chooses `m = 1 + ceil(2M/(a²W))` when `W ≥ 1` and includes the empty-cut branch below weight one. The certified multiplier is at most `2 + 2M/(a²W)`. The exact tuned horizon is therefore near-linear in the vertex count when that ratio is polylogarithmic. It can exceed a vertex-near-linear horizon on unrestricted dense graphs.

`efg_le_of_thinning_radius` also gives quantitative additive stability. For a positive allowed increase `s`, write `r = s/2`. With positive vertex count and `r W ≥ 2`, every budget `U ≤ W + r W²/(4n²+2r W)` satisfies `efg(n,U) ≤ efg(n,W)+s`.

These are finite mathematical and pricing reductions. The complete addressed-machine bit time, efficient general exact-factor computation, and unrestricted dense vertex-near-linear uniform horizon at the original factor remain open.
