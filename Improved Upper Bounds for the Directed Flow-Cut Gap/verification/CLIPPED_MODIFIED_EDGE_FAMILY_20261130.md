# Uniform edge family at the clipped modified weight

For a nonempty original graph with total edge weight W, discard the lengths at most 1/(2n), double the remaining lengths, and cap them at one. Let q be that modified weight vector and Wq its total. Every original threshold-one demand remains a demand under q.

`ExactFlowCutGap.edge_uniform_at_clipped_preprocessed_weight` gives a uniform family of at most ⌈2n log(n(2W+n))⌉ + 1 cuts. Every cut hits the original threshold demands, with marginal at most 8 efg(n,Wq) w(e). The weighted graph may be dense. The horizon uses the original total W. The marginal factor uses the actual clipped total Wq.

Every positive q length is at least 1/n. The common update size 1/(2n) yields the logarithm bound in the existing multiplicative-weights argument. The proof handles a zero modified factor with one empty cut. The existing drop-and-double theorem retains its original statements and uses the same argument.

Clipping can reduce the modified weight parameter. The original factor follows when Wq ≤ W, or under a sufficient factor comparison. The unrestricted original-factor dense case remains open.
