# Uniform edge sampling at original weight one

For an original graph with total actual arc weight one, every path for a
threshold-one demand contains every positive-weight arc. Indeed, a simple
path omitting a positive arc has weight below one. When there is a reachable
threshold demand, the positive-weight arcs therefore number fewer than the
vertices. Each positive-weight arc alone is a valid cut. When no threshold
demand is reachable, the empty cut is valid.

`RationalUnitBudgetEdgeFamily.cuts` checks the empty cut first. Otherwise it
repeats the singleton cut for arc `e` exactly `floor(2n·w(e))` times in
row-major order. The quotas sum to at least `n` because at most `n` positive
arcs incur rounding loss, and the sum is at most `2n`. Each arc appears in a
fraction at most `2w(e)` of the list. For at least two vertices, the exact
original factor `efg(n,1)` is one. This gives a uniform family of at most
`2n` cuts at twice the original factor.

`RationalUnitBudgetEdgeWire.draw` checks the graph frame and original unit
budget. It requires positive vertex count, derives threshold-one demands
from the rational lengths, and requires an empty explicit-demand field.
`draw_used` gives the exact unread suffix and used-bit bound with sufficient
tape. `draw_valid` proves each returned cut is valid. The finite fair-tape
law gives the bounded-rejection failure probability at the selected list
length and deletion marginals at most `2w(e)`.

This branch uses rational comparisons, demand checking and quota
construction. It makes no priced-cut search or factor enumeration. The
theorem applies at original weight one. The general exact-factor runtime
and unrestricted dense edge horizon remain open.

The [executable fixture](UnitBudgetEdgeWireSmoke.lean) checks all five cuts
on a three-vertex chain with weights `1/5` and `4/5`, the three used bits
and four unread bits, and the dense no-demand case. It also checks rejection
of malformed and off-budget frames.
