# A short original-budget family from mandatory arcs

For a rational threshold graph with at least four vertices, write W for
the total actual edge weight and M for the actual arcs with weight
strictly greater than W − 1. When W > 1, each reachable original
threshold-demand path contains every arc of M. Such a simple path has
at most n − 1 arcs, so its remaining weight is at most
(n − 1 − |M|)(W − 1), with subtraction on natural numbers.

The guarded family accepts when this upper bound is at most 3/4. If a
reachable demand path exists, M has at most n arcs and retains at least
1/4 of weight. The implementation checks these two facts directly. If
either check fails, no original demand path is reachable and the sole
cut is empty. Otherwise, normalize M to total weight one and construct
the integer quotas directly. Each listed cut contains a single
mandatory arc and the list has at most 2n cuts. For each original arc,
its frequency is at most eight times its weight. The exact original
factor is at least two, giving the bound four times that factor times
the original weight. The code uses the original frame, arc counts,
weights and quota arithmetic without a demand search, priced-cut
search or factor query.

Lean verifies validity, bounded rejection and original-factor
marginals on the prescribed finite fair tape. With sufficient tape,
the draw leaves the exact unread suffix. The executable fixture tests
a five-vertex graph with 17 positive arcs and W = 5/4 at guard equality.
It also checks both reasons the guarded singleton empty cut is used,
and refusal outside the guard or for malformed source. Complete
structural bit time and the unrestricted dense horizon remain open.
