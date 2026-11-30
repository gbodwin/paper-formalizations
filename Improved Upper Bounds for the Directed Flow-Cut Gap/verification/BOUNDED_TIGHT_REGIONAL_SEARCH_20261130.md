# Bounded tight-constraint search

In a bounded rational region, an extreme real minimizer is determined by all its tight rows. A basis for the span of their normals can be represented by at most one tight row per coordinate. Any feasible solution making these chosen rows tight also makes every original tight row tight. The difference from the minimizer vanishes against their spanning normals, so the exact rational solution equals the minimizer.

The compiled evaluator projects each region onto the active coordinates and visits only subsets no larger than that dimension. It solves each candidate using the same rational solver and evaluates a feasible result immediately. The traversal can stop at the established universal ceiling. The public exhaustive reference and the exact answer for real weights and prices at every nonnegative rational budget are preserved.

The executable checks cover two exact endpoints of a one-dimensional system with redundant rows, the empty zero-dimensional system, all 29 choices of up to two of seven positions, early termination on 200 positions, and the exact factors of a one-edge region and a zero-weight region. The general worst case still requires exhaustive graph, demand, and bounded-size constraint search.
