# Solve the exact rational factor by weak components

If every actual arc stays within one label class, the entire graph has a
given nonnegative all-cost rounding factor exactly when all label
restrictions have that factor. The upper implication assembles local cuts
and adds their costs over disjoint arc sets. The reverse implication
zeros prices outside the queried block and intersects the original cut
with that block. Paths retain their lengths, graph arcs and threshold
demands within the represented block.

The rational routine uses the canonical weak labels of the full graph.
A zero-weight arc can join two parts and must be retained in the
connectivity analysis. Each represented label is solved once using the
existing exact positive-support solver, with all other vertices isolated.
Lean proves the maximum reproduces the original least exact integer
factor, including the empty graph. The per-block solver may still
enumerate cuts and solve exponential exact feasibility systems.
