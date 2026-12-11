# Executable constrained horizon from a certified lower factor

The routine computes the existing certified lower factor from the
original weighted graph. It counts positive nonloop arcs whose target
marginal at that lower factor is below one. This gives an upper bound
on the number of constrained coordinates at the universal factor.
The result has at most one more slot than that computed count, and
every edge has marginal at most twice the original universal factor
times its original weight.

If the computed constraint set is empty, the routine returns the full
eligible cut in one slot without invoking either demand enumeration or
the family search. Otherwise, it uses the existing exact rational
optimizer with the smaller horizon. The optimizer remains exhaustive.
Neither route evaluates the exact universal factor.

The native fixture checks the direct route for a five-vertex graph with
20 original demands and a separate graph with one constrained arc.
The latter searches through two slots and chooses the optimal singleton.
The earlier literal sampler and rejection fixture retain their exact output.
