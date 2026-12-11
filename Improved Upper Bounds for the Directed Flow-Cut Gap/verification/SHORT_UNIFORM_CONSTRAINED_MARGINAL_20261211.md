# Uniform families indexed by constrained arcs

For the original weight total W and universal factor α = efg(n, W),
retain as constraints only positive nonloop arcs with 2αw(e) < 1.
If there are c such arcs, there is a nonempty uniform list of at most
c + 1 cuts. Every cut meets every original threshold demand, and the
marginal at each edge is at most 2αw(e).

The exact probability law is projected to the constrained coordinates.
Carathéodory compression and flooring preserve the earlier coefficient.
Each projected cut is lifted to an original-demand cut on positive
nonloop arcs. The omitted positive arcs have target bound at least one,
and all other omitted arcs have zero frequency in the lifted family.

The proof can improve the horizon for dense instances with many large
weights. Arbitrary dense instances can still have quadratically many
constrained arcs. This is an existence theorem, and the executable
exhaustive search retains its earlier positive-nonloop horizon.
