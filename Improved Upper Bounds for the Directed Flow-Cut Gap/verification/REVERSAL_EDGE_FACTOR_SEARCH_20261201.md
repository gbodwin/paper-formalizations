# Arc reversal in the exact edge factor search

`EdgeFactorReversal.factor_reverse_iff` reverses each simple path and maps cuts and prices back by swapping the endpoints of each arc. Reversal preserves threshold-one demands, the total weight, and the integral and fractional costs. Thus the edge rounding factor is the same in either orientation.

The executable keeps a degree-ordered graph if the sum of squared outdegrees is at most the sum of squared indegrees. The test is invariant under relabeling. At least one direction of every graph passes, and both pass when the two sums are equal. `RationalUniversalEdgeFactor.compute_compiler_eq` proves that this filter preserves the exact universal factor at every rational budget. The retained region search remains exhaustive.

`EdgeFactorOrientationSmoke.lean` checks a fork, relabeling, and a tied cycle. On the three-vertex degree-ordered enumeration it retains 23 of 26 candidates.
