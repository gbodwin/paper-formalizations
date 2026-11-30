# Degree-ordered exact edge-factor search

The exact evaluator can restrict its loopless search to adjacency matrices whose vertex outdegrees are in nondecreasing order. Every loopless graph admits such a relabeling. Lean verifies that relabeling preserves the total fractional weight, each path's weight, threshold demands, the support of returned cuts, and the original cost guarantee.

The compiled evaluator uses this filter before enumerating reachable demand sets and rational regions. Its exact result at a rational budget covers all real weights and real prices. The remaining search is exhaustive, and vertices with equal outdegrees can still have multiple admissible orders.

The native fixture checks a concrete directed relabeling and acceptance of the empty graph. The exact small-case outputs and capped-budget fixture retain their previous results.
