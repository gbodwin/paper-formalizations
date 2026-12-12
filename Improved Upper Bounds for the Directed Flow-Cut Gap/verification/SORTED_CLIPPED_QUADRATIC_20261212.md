# Sorted clipped weight test

The clipped guard now sorts the retained reweighted rational values
and scans them once. At each threshold it keeps the sum of squares
of values already visited and the sum of remaining values. These
give the clipped mass exactly, including repeated thresholds. The
scan can stop at the first accepted threshold.

Lean proves the same Boolean decision as the direct test and an
exact counter bound of at most one threshold comparison per retained
value. The initial budget comparison bypasses sorting and the scan
when the reweighted weight is already within budget. The rational
cut constructor and literal wire retain the previous correctness
guarantees at the exact original factor.

The counter covers threshold comparisons after sorting. It excludes
merge-sort comparison costs, rational bit time, the distance and
corridor preparation, and the exact-factor and cut-list searches.
