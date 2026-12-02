# Short quota families across original path blocks

A positive family of length at most T can be repeated and
truncated to exactly T slots. Every slot preserves membership
in the original family. The occurrence frequency of each
predicate increases by at most a factor of two.

For a rational graph, supply a finite set of arc blocks so
each original simple threshold-demand path stays in a block.
Each positive actual arc can belong to at most b blocks.
A block must satisfy the earlier or refined surplus guard on
its own total weight, or have total weight below one.

The below-unit blocks can use the empty cut. Every other block
has at most 2n quota cuts, evaluated in the original ambient
dimension. Their factors are bounded by the factor at the
original total weight W. Padding gives 2n common slots. The
union at each slot hits every original threshold-demand path.
The resulting uniform family has marginal at most
8b·efg(n,W)·w(e) on each original arc.

The executable two-block fixture forms families of 44 and 43
cuts in a 22-vertex graph with 152 positive arcs and original
weight 12/5. It checks that padding and joining give 44 cuts
with the demanded arc choice in each block. The theorem assumes
the supplied path coverage, overlap and local budget conditions.
