# Original-budget guarantees from the search level

For n > 0, let W be the original total and f = efg(n,W). Choose a positive integer T ≥ n and run ShortFamilySearch.run on the rational graph. Let k be the returned level. For each nonnegative integer a, let B(a) be the sum of original weights on actual arcs with a w(e) < 1/T. Equality at the cutoff keeps the arc available. Nonarcs contribute zero.

## A lower bound from the same search

ShortPriceObstruction.separates proves that every integer a < k admits nonnegative real prices under which **every** valid cut avoiding the forbidden arcs costs more than a times the weighted objective. This statement concerns all allowed cuts, including when there is no short uniform witness. The proof uses the real all-price condition in the rational recurrence and the one-sided bisection invariant. It does not assume monotonicity of approximate success.

ShortPriceMass.lower proves, for every such a,

    a / (1 + a B(a)) < f.

Indeed, suppose f (1 + a B(a)) ≤ a. Then f B(a) < 1, so the original oracle applied to the indicator of the forbidden arcs supplies a valid cut avoiding them. For arbitrary nonnegative prices let m be the minimum cost of such a cut. Add m to the price of every forbidden arc. Every valid cut now costs at least m. Applying the original oracle bounds m by f times the original weighted objective plus f m B(a). Rearranging contradicts separation, including equality at the budget boundary.

ComputedPriceLower.collect takes the maximum of the floors of these strict lower bounds plus one. The empty maximum is zero. JointPriceReport.inspect uses one search at T = 2n, a discount candidate, and their better exact score. It combines the computed lower bound with the earlier dimension and total-weight bound. The report uses no additional cut queries for its lower bound. The separating real prices themselves are existential.

## How large is the loss?

Take a = max(k−1,0) and H = 1 + ceil(a B(a)). ObservedPriceLoss proves k ≤ H f. Therefore the uniform output has marginal at most 4 H f w(e). At T = 2n the same bound holds for the joint list, with at most 4 n bitLength(ceil(2n(2(2n)² + 2n))) + 1 entries. BinaryJointDraw on the fair tape has bound 8 H f w(e), including the default after rejection. The independent guarantee at the clipped budget still applies.

If a B(a) ≤ 1 then the report always accepts. Acceptance alone suffices for the bounds 8 f w(e) for the joint list and 16 f w(e) for the fair draw. Refusal implies H > 2. It does not disprove the target at the actual original factor. H need not be small under the proved general estimate, so a uniform polylogarithmic loss relative to the original factor remains open on unrestricted dense graphs. Price minimization may be exponential and this is not an efficient exact computation of f.

## Reproducible edge cases

The fixture checks the strict threshold, the rational ceiling, nonarc masking, zero level, the asymmetric three-vertex joint list and a failed probe. On a nine-vertex directed path seven arcs weigh 11/100 and the last weighs 23/100. At T = 9 and a = 1 only the last arc is allowed, so its required frequency of one exceeds the relaxed target 92/100. This is a single probe at T = n, separate from the joint report at T = 2n.
