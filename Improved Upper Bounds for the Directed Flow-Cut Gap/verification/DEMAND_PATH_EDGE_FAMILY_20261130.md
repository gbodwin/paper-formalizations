# Original-factor edge families on demand paths

For a graph on `n > 0` vertices, let `α = efg(n,W)` at the original total weight `W`. Include in every cut the actual arcs with `1 ≤ 16 α w(e)`. In the residual graph, retain only arcs on simple paths for an original threshold-one demand. Any original demanded path either meets an included arc or remains a path in the retained graph.

`ExactFlowCutGap.edge_uniform_after_retaining_demand_paths` gives a uniform family of valid original cuts with marginal at most `16 α w(e)` per arc. The horizon uses the exact factor, the positive-arc count, and the capped total of the retained graph. The theorem covers dense inputs with few relevant positive arcs. A uniform vertex-near-linear bound for unrestricted dense inputs at the original factor remains open.
