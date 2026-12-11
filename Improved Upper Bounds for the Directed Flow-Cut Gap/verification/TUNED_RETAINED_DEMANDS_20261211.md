# Tuned thinning after paying heavy arcs

Let the graph have at least two vertices, original total weight `W`, and `a = efg n W`. The proof first pays the arcs with `40 a w(e) ≥ 1`. It retains the edges on simple paths for original demands in the residual graph after deleting the paid arcs.

The retained graph can have smaller mass. The proof uses the original cap `W` and original precision `a m` throughout the bound. The adapted multiplier is `m = 1 + ⌈2M/(a²W)⌉`, with `M` counting positive-weight arcs in the retained graph. Lean proves this multiplier is at most the one using all original positive arcs. When the paid arcs already cut every original demand, the adapted multiplier is one.

`edge_uniform_tuned_retained_demands` supplies a uniform family at `factorScaledEdgeHorizon n m W`; every cut meets the original demands and every arc has marginal at most `40 a w(e)`. For `W < 1` the family uses empty cuts. A polylogarithmic multiplier gives the vertex-near-linear conditional horizon. The unrestricted dense horizon, efficient general exact-factor evaluation, and complete addressed-machine bit time remain open. The reduction is a finite mathematical existence theorem.
