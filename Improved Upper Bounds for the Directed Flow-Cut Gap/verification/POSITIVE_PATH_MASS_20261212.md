# Count positive reweighted arcs on one demand path

The path-based sufficient condition can use a positive integer d in
place of n. When any retained threshold demand has a path, require
one retained threshold path with at most d positive reweighted arcs.
Zero reweighted arcs contribute zero to its weight. The clipped mass
at threshold 2/d is at least 1/d on the positive arcs alone.

At original weight W at least one and exact original factor a,
the required scalar inequality is now W*d ≤ 2*(a-1)*(a*m), where m
is the positive horizon multiplier. The factor, budget and uniform
horizon are the same as in the n-based version. At smaller budgets
the empty residual cut still suffices. The theorem also accepts a
short path with at most d arcs, and the original n-based theorem
remains available with its original signature.

This result is conditional on the scalar inequality and on the
positive support of a surviving path. It does not implement a search
for such a path or an unrestricted original-factor construction.
