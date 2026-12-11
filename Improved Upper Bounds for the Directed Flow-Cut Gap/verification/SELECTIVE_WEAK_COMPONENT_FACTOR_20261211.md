# Selective weak-component factor

`SelectiveWeakComponentFactor.evaluate_factor` identifies the executable
result with the exact instance factor for every finite rational input in
the library's adjacency and weight representation. Weak labels use all
actual arcs, including zero-weight arcs.

A component with at most two positive nonloop tails or at most two
positive nonloop heads has factor at most one. The evaluator calls the
exact positive-support solver only for represented components outside
that bound. A positive maximum from those searches dominates the small
components. If the maximum is zero, a single empty-cut feasibility query
on the original threshold demand set decides between zero and one.

`evaluate_searchedBlocks` identifies the count of represented components
sent to exact search. `evaluate_emptyQuery` identifies the condition for
the empty-cut query. The search on the remaining components is
exhaustive. The graph restrictions retain the original ambient
dimension. These theorems give the exact result and branch accounting.
A complete addressed-machine runtime bound remains open.

The executable fixture exercises both branches on a three-cycle and a
disjoint two-arc path. It changes the cycle edge weights from one-half
to one-third and verifies both the factor and which query branch ran.
