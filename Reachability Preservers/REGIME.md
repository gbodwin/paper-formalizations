# When do the bounds guarantee linear size?

[Figure 1 ledger](COVERAGE.md) · [Lean proof](verification/Regime.lean)

Pages 4–5 of arXiv 1710.11250v3 draw a conclusion about linear size from Theorems 1, 5 and 6. The small-source conclusion survives. One parenthetical implication is false. The displayed lower bounds support a strict growth condition in the caption. They leave its equality boundary undecided.

## What the verified estimates imply

Write R(n) = RP(n,p(n),σ(n)). Assume eventually n ≥ 2, 1 ≤ σ ≤ n and 1 ≤ p ≤ nσ. The argument counts σ allowed sources, so unused sources may occur. The diagram's σ ≤ p applies when counting used sources. Both examples below also satisfy σ ≤ p.

If either eventually σ³ ≤ n or p³ = ω(n²), the following hold separately.

* R(n) = O(n) exactly when pσ = O(n).
* R(n) = ω(n) exactly when pσ = ω(n).

The second condition for applying the results is the same as p = ω(n^(2/3)). The first includes σ = o(n^(1/3)) and equality σ³ = n. A sequence may oscillate between bounded and unbounded ratios. Failure of a uniform linear upper bound then need not give growth faster than every linear function.

The propositions linear_iff and superlinear_iff are proved for functions on natural orders. Eventually means that some index works for all subsequent indices. Linear means a fixed natural constant times the order eventually suffices. Outgrows means that for each natural multiplier the ratio comparison eventually holds strictly. These integer comparisons suffice for nonnegative counts. The natural quantifiers are part of the Lean statements.

## Page 4, lines 268–280

The printed parenthesis says σ > n^(1/3) and pσ > n imply n⁴σ⁶ > p⁹. For t ≥ 2 take n = p = t³ and σ = t². Both antecedents hold, yet n⁴σ⁶ = t²⁴ < t²⁷ = p⁹. The exact feasible counterfamily is large_source_counterexample.

The implication needed for the surrounding sentence is instead

    σ³ ≤ n and n ≤ pσ imply n⁴σ⁶ ≤ p⁹.

Indeed n⁴σ¹⁵ ≤ n⁹ ≤ p⁹σ⁹, and σ is positive. This is small_source. Theorem 6 then applies directly.

## Figure 1, lines 302–310

The earlier pairwise discussion at lines 244–254 uses p = ω(n^(2/3)). The caption changes this to p = Ω(n^(2/3)) together with pσ = ω(n). Here is a sufficient repair using the former comparison, including source restrictions.

For any integer k ≥ 0, lower proves the finite implication

    nk⁵ ≤ pσ and n²k⁶ ≤ p³ imply nk ≤ 360 RP(n,p,σ).

If nk ≤ 2p, the bipartite construction forces at least p/9 edges. Otherwise k ≥ 1. Put u = ⌊nk⁵/p⌋. Then 1 ≤ u ≤ σ and up ≤ nk⁵ ≤ 2up. The capacity p ≤ un follows from 2p² ≤ (nk)² ≤ n²k⁵ ≤ 2upn. For the smaller source count,

    n⁴u⁶p⁶ ≤ n⁴(nk⁵)⁶ = (n²k⁶)⁵ ≤ p¹⁵.

Apply the unconditional Theorem 6 at u and use lift to enlarge the allowed source set to σ. This gives (nk)⁵ ≤ 2n⁴pu ≤ 2(180 RP)⁵, proving the stated factor. Monotonicity is in the number of allowed sources at the same vertex count and demand count. Theorem 14 is unnecessary.

For each c take k = 360c+1. Under either scope condition, eventually pσ ≤ k⁵n or R(n) > cn. Under the small-source condition this uses small_source and Parabola.dimensions in the case pσ > k⁵n. Under the second condition, p³ eventually exceeds k⁶n² directly. Conversely Theorem 1 gives R(n) ≤ (3+c)n whenever pσ ≤ cn. Combining these comparisons proves both equivalences.

## What happens at equality?

For t ≥ 2 take n = t³ and p = σ = t². Then p³ = n² and pσ = tn. These feasible points meet the caption's asymptotic tests along the cube orders. But p⁹ = t¹⁸ < t²⁴ = n⁴σ⁶. Theorem 6 does not apply directly. Theorem 5 at d = 2 gives the scale n, with no growing factor.

The obstruction extends to direct application on any smaller order a ≤ n and smaller demand count b ≤ p followed by padding. The Lean theorem smaller_scales proves, whenever p³ ≤ n², for every d ≥ 1 and every source count u,

    a^(2d) b^((d−1)(d+1)) ≤ n^(d(d+1)),
    a⁴u⁶ ≤ b⁹ implies a⁴bu ≤ n⁵.

The first follows by cubing the comparison and using (d−1)(d−2) ≥ 0 for positive integers d. The second follows by taking sixth powers and bounding a²⁰b¹⁵ by n³⁰. The larger right sides are exactly the corresponding powers of n.

These are upper bounds on the numerical expressions supplied by the lower-bound theorems. They give no upper bound on actual RP. In particular, the Lean proof does not disprove the caption's graph-theoretic conclusion, decide the remaining regime, or evaluate later work. It identifies the limit of this inference and supplies a corrected sufficient condition.
