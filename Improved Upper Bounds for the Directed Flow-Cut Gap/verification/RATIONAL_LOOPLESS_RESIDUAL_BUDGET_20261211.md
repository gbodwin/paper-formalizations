# Residual budget after discarding self-loops

Simple demand paths do not traverse self-loops. The residual certificate
counts the modified weight on surviving off-diagonal arcs, using the
original total weight and the certified lower factor at that total.
When the residual fits, Lean proves the existing family on the original
graph has the vertex-count horizon and factor-eight marginals at the
original universal factor. Either old guard implies the new budget
inequality. The new condition can also hold when both old guards decline.

The native example has original total 13/10. Omitting a positive
residual loop drops the certificate mass from 7/5 to 4/5, while the
original graph and demand stay intact. All 31 resulting cuts pass the
original-demand check. Efficient general exact-factor computation
and a compact original-factor family for arbitrary off-diagonal
residuals remain open.

A separate lower bound applies to the existing exhaustive inventory
when invoked. With k eligible arcs it charges at least 2^k units.
This includes 2^(n(n−1)) for the complete loopless graph with no
forbidden arcs, even if the demand list is empty. This bound concerns
the inventory stage. Earlier decisions can skip it.
