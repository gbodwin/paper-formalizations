# Optimize the clipping threshold for a retained path

For a retained threshold path with at most d positive reweighted
arcs, each arc contributes at least t*q - t^2/4 to the clipped
mass at a nonnegative threshold t. Their joint weight is at
least one. The resulting lower bound on the budget allowance
is maximal at t = (2*a-1)/(a*d), where a is the positive
original-budget factor.

The optimized numerical condition is 2*W*d ≤ (2*a-1)^2*m.
The exact rational floor of (2*a-1)^2*m/(2*W) gives the
largest nonnegative scalar span. The guard requires it positive.
Finite integer distances decide the positive path premise.
Lean proves that the literal result agrees with the existing
clipped constructor whenever it succeeds.

The native check evaluates the original factor one and verifies
the optimized guard on an actual 41-arc unit-budget path. The
guard succeeds at multiplier 82 with span 41. The earlier
formula has span zero at factor one. The test runs the guard.
The full cut-list constructor and the general exact-factor
fallback remain unchanged.
