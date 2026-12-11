# Check the exact factor with no feasibility trials

Count actual positive nonloop tails and heads separately within each
represented weak component. The option returns the exact least integer
factor when the smaller count is at most two in every component. A
larger count causes refusal. The test preserves all original arc lengths,
including zero-weight arcs used as connectors.

The accepted route uses the existing support scan, the measured
threshold demand computation and the empty-cut closure check. It
returns zero if no reachable threshold pair requires separation and
one otherwise. No accepted component builds trial constraints or
enumerates candidate cuts.

For a supplied positive bound on the stored rational field widths,
Lean bounds the recorded label, support, demand and closure fees by an
explicit polynomial in the vertex count and width. The restricted
matrix construction and representative list operations use the ordinary
Lean data structures. This fee bound does not give complete
addressed-machine bit time. The result remains an opt-in factor query.
