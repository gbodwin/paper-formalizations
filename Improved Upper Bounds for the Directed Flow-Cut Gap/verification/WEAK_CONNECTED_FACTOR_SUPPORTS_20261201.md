# Weakly connected supports for the exact edge factor

The universal rational edge-factor evaluator screens out disconnected supports before exact region enumeration. The screen uses the checked counted path search on the symmetric adjacency of the original Boolean matrix. Degree ordering and reversal preserve the screen.

To see why this retains the exact factor, first remove loops using the existing domain reduction. Add zero-weight arcs from outside the weak component of a fixed vertex into that vertex. Any existing connected pair remains in its original component. A path between such endpoints cannot use a new arc, since the new arcs only enter the center component and no arc leaves it. The augmented graph has the same total weight. Its valid cut restricts to the original arcs, with no increase in cost.

The existing compiler equivalence proves that the screened evaluator returns the same universal integer at the same rational total, including its guarantee over real weights and prices. Screening reduces the support domain. The remaining search over graph supports and rational regions is exhaustive.
