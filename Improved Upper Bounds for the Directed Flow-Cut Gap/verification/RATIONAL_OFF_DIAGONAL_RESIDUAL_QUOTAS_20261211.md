# Unit and near-unit off-diagonal residual quotas

A compact family on the graph with self-loops removed lifts to the
original graph as the same ordered list. The original vertex count
stays fixed. The upper bounds for the horizon and edge marginals
increase monotonically with the original mass.

After removing the paid nonloop arcs, a processed residual with mass one
can use the unit quota constructor. Its family has at most twice the
vertex count in cuts and gives factor-four marginals at the original
universal factor. The near-unit condition yields at most four times the
vertex count plus two cuts and factor-eight marginals. Both constructions
reattach the paid arcs to each cut and require a positive certified lower
factor. They use the quota routines directly.

Native tests on five vertices check ten unit cuts and twenty near-unit
cuts, all hitting the original demands and containing the paid arc.
The tested original graph includes a positive self-loop that causes
the earlier residual guard to decline. The residual quota route
leaves the unrestricted off-diagonal case open.
