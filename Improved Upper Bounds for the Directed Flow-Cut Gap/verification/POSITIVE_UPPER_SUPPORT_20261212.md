# Positive minimal support and incremental candidate search

The exact upper-certificate builder now considers the existing inclusion-minimal cut inventory on positive-weight arcs. It still validates demands in the entire original graph and keeps the original proposed marginal caps. Lean proves that each positive-mass cut in an accepted witness contains only positive-weight actual arcs. Replacing each such cut by a valid minimal subset can only decrease marginals. Zero-mass entries can reuse any positive-mass support cut, which exists by normalization.

The executable tries support tuples depth first and stops at the first accepted mass solution. Lean proves equality with ordered exhaustive tuple search on the minimized inventory. The builder still allocates that inventory, and both the running time and its memory in general remain potentially exponential. The computed least-factor and literal sampler results retain their original validity and fair-law guarantees.

The native fixture uses an original directed cycle with two half-weight arcs and one zero-weight arc. It returns two checked singleton cuts and omits the zero-weight arc from both.
