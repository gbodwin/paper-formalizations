# Uniform family from residual components

The fixed-length rounding argument allows any prescribed number of slots
at least one more than the coordinate count. It uses the exact law in each
block and preserves the factor-two marginal bound at that common length.
Each surviving original demand path must have its residual coordinates
within one block, and the blocks must be disjoint. Their aligned union and
the paid cut meet every original demand. A coordinate is charged to at
most one block. Weak components after the paid arcs are removed meet this
block condition.

The rational algorithm derives weak-component labels after removing the
certified paid arcs. Its corridor is computed using original demands. If
`r` is the total number of certified residual coordinates and `c` is the
largest count in a component, the restricted inventory is searched with
at most `c+1` slots and at most `(c+1) * (2^r)^(c+1)` ordered families.
These bounds use the original weight budget and factor. The native fixture
checks a reduction from eleven slots to six on two disjoint chains, and a
three-cut ratio-one solution on a separate chain.

A connected dense residual graph can still have quadratic size. The
search remains exhaustive, and this family-count bound does not give
complete addressed-machine bit time.
