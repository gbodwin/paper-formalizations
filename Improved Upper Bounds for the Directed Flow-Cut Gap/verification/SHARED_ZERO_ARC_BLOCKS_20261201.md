# Uniform edge cuts with shared zero-weight arcs

The original total weight `W` and exact factor `α = efg(n, W)` are used
throughout. Every original simple threshold-demand path must lie within
a block. A positive-weight arc belongs to at most one block. Blocks can
share zero-weight arcs.

Under the small-weight-mass condition in each block, the uniform family
uses the same common list length `ceil(2 k log(4 α k W + n²)) + 1`.
Every index is a valid original cut, and the marginal for each original
arc is at most `8 α w(e)`. A local cut never contains a zero-weight arc
because its nonnegative occurrence count divided by the positive list
length has upper bound zero. Accordingly, taking the union can preserve
the bound even when those arcs occur in several restricted graphs.

The per-block bound of `k` positive arcs remains sufficient for the
small-mass condition. The earlier disjoint-block and weak-component
theorems retain their prior statements. The unrestricted dense-graph
vertex-count horizon remains open.
