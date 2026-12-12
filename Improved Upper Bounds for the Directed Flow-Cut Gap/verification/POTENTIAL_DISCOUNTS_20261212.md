# Moving the discount between directed arcs

Each original demand source s may use its own nonnegative incoming and outgoing vertex allowances and potential h. The common discount D on every pair must be at least 1/(2n). For every arc i → j, require

    D(i,j) + h(j) ≤ outgoing(i) + incoming(j) + h(i).

The sum of the allowances plus h(s) must be at most 1 + h(t) for each original threshold pair (s,t). The potential differences cancel on the path, so the sum of discounts along every simple demand path is at most one. Use the same adjusted weights for all sources, obtained from twice the original weight by subtracting D, deleting nonpositive values, raising smaller positive values to 1/(2n), and capping at one.

For n > 0, if the adjusted total is at most W, PotentialDiscountFamily.family gives a uniform edge family of at most ceil(2n log(n(2W+n))) + 1 slots separating the original demands with deletion marginals at most 8 efg(n,W) w(e).

## Rational sufficient test

Choose a common potential h with outgoing allowance 1/n per vertex and zero incoming allowance. Check that increases along actual arcs are at most 1/(2n), and that h(s) ≤ h(t) on the original threshold list. Set D(i,j) to the larger of 1/(2n) and 1/n + h(i) − h(j). RationalPotentialDiscount.accept checks the local and endpoint inequalities and the actual adjusted total. On nonarcs the discount is immaterial to the total. A certificate is sufficient. No general existence or efficient synthesis of such potentials is claimed.

The native graph has a directed twelve-vertex chain with weight 1/11 on forward arcs and weight 1/5 on all 66 backward arcs. W = 71/5. The flat discount gives 1319/60 and fails. Choosing h(i) = i/24 lowers the adjusted mass to 1343/120. The reachable demand from 0 to 11 survives. Separate test inputs violate the local bound and the endpoint order. The test checks hypotheses for the existence proof. It does not construct the uniform family.
