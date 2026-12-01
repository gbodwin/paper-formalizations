# Uniform edge families on disjoint arc blocks

Let `W` be the original total edge weight and `α = efg(n, W)` the original
exact edge factor. Suppose there are finitely many pairwise disjoint sets of
arcs such that each original simple path for a threshold demand stays
within one block. Paths for a single demand may use different blocks.

`edge_uniform_of_disjoint_path_blocks` takes the small-weight-mass bound
separately in each block. A common uniform index has
`ceil(2 k log(4 α k W + n²)) + 1` entries. At each index the global cut
is the union of the selected block cuts. Every original threshold path
is hit by a cut from its block. An arc belongs to at most one block,
so its deletion marginal is at most `8 α w(e)`. A zero original
factor gives a valid empty cut.

`edge_family_of_small_mass_atMost` uses an upper bound on the graph's
total weight in the initial multiplicative-weights potential estimate.
This permits every restricted graph to keep the original common horizon.
The earlier small-mass theorem uses its own total weight as that bound.

`edge_uniform_of_disjoint_blocks_positive_arc_count` supplies the
small-mass premise when each block has at most `k` positive actual arcs.
The weak-component corollary uses a label that stays constant along actual
arcs. When each component has at most `n` positive arcs, the result
attains the vertex-count horizon even if the graph has many more positive
arcs in total.

These are finite existence theorems. The unrestricted original-factor
vertex-count horizon and efficient general construction remain open.
