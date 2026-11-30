# Exact universal edge factor at a rational total weight

`RationalUniversalEdgeFactor.compute n W` is an executable natural number for a nonnegative rational budget. The proof `compute_eq` identifies it with `ExactFlowCutGap.efg n W`, whose quantifiers include every real nonnegative weight assignment of that total and every real nonnegative price vector.

The computation enumerates labelled graphs and demand sets. For each pair it builds a bounded rational region of fractional weights and capped distance potentials, with the original threshold one and actual edge budget. For every real price vector, the list of rational feasible points contains an objective minimizer. The proof uses the extreme point of the optimum face and uniqueness under its tight rows. A candidate preserves every supplied demand, including when the original pair is unreachable. The maximum of the exact rational instance factors is therefore the exact universal factor.

The computation is exhaustive in the graph, demand, and tight-row choices. The separate rational instance oracle also uses exhaustive search. A polynomial-time algorithm for the general exact factor remains open. The native checks cover both endpoints of a nonintegral interval and whole universal runs at dimension zero and one.
