# Precomputed exact budget cutovers

A candidate integer factor fails when some graph, weights and prices
make every valid cut cost strictly more than the scaled fractional
comparator. Normalize the prices so all valid cuts cost at least one.
Capping each price at one preserves those inequalities. A finite set of
rational prices then suffices for each graph and demand set across all
budgets and real weight vectors.

For each rational price, the projected weight region is a bounded
rational polytope. The test first checks whether strict failure is
feasible. It then minimizes the total over the corresponding closed
region and checks the strict inequality again at the minimum. Lean
proves that the resulting rational cutover and endpoint flag exactly
describe which budgets admit a failure. Convex interpolation proves the
strict case above the cutover.

The table has one optional cutover for each integer below `n−1`.
Given the precomputed table, a rational query counts the failing integers
and returns the exact universal factor. For each reachable power-of-two
level the cutover equals the infimum in the critical-window theorem.
The associated flag distinguishes whether the factor reaches the level
at that infimum.

The [interval fixture](RationalStrictBudgetSmoke.lean) checks open and
closed endpoints and infeasibility. The [one-arc fixture](RationalEdgeBudgetThresholdSmoke.lean)
computes the weight-one cutover. The [lookup fixture](UniversalEdgeBudgetProfileSmoke.lean)
checks supplied endpoint tables and the empty profile at one vertex.
General table construction enumerates graphs, demand sets and rational
regions. Its time and the bit widths of the precomputed records do not
have a general polynomial bound in this proof.
