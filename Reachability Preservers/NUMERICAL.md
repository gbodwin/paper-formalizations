# Theorem 15 with integer parameters

[Geometric proof](GEOMETRY.md)

The final exponents in arXiv 1710.11250v3 survive the repair. For every n ≥ 2, 1 ≤ σ ≤ n and 1 ≤ p ≤ nσ satisfying n⁴σ⁶ ≤ p⁹, the direct torus argument with two elementary boundary cases gives

    n⁴pσ ≤ (2304 B² RP(n,p,σ))⁵.

Here B is fixed by the assumed vector families. This gives Ω(n^(4/5) p^(1/5) σ^(1/5)) uniformly on the full feasible range. The unconditional [parabola proof](LOWER-BOUNDS.md) with constant 180 remains independent. The new proof uses its elementary counting, chain, bipartite and padding results but never invokes that lower-bound theorem.

## Theorem 14, lines 1165–1186

[Families](verification/TorusScale.lean) spells out the external input. Fix natural constants M,R,A. For every integer t ≥ R with t > 0 there is an integer radius r in [t,At] and a finite set C of integer vectors of Euclidean length at most r, with r² ≤ M·card(C)³. For each (a,b) in C we need a > 0, a ≤ 2b and b ≤ 2a. For each ordered pair of distinct vectors c,d we need c·d < c·c. The paper's open cone suffices for these weak boundary inequalities. Strict projection is an explicit hypothesis. We do not infer it from ordinary convex position or verify that reference [4] supplies it.

The usual uniform reading of Θ(r^(2/3)) for all sufficiently large integer radii supplies the size clause with A = 1. Only the lower half is needed. A fixed A also accommodates radii separated by bounded multiplicative gaps. Mere unboundedness supplies no such fixed A. There is no inference from an arbitrary subsequence to every order.

Set b = M+R+1 and B = (A+1)b. For q ≥ 1 apply the hypothesis at t = bq³. Since b²q⁶ ≤ M·card(C)³ and M ≤ b², we can select exactly q² vectors and allow radius Bq³. Families.rich carries all the vector conditions to this subset. The theorem uniform needs only this last family property, Rich B.

## Printed scales, lines 1455–1536

[Exponents.lean](verification/Exponents.lean) works over any linearly ordered commutative ring of the stated kind, in particular over the reals. For positive parameters the displayed ideal formulas are encoded by h²p = nσ, w¹⁰n³σ⁷ = p¹³ and r¹⁰n³ = (pσ)³. The conclusions below assume those equations. They do not assume that the real scales are integers.

| Item | Pinned lines | Checked consequence |
|---|---|---|
| radius_iff | 1512–1517 | 1 ≤ r exactly when n ≤ pσ. |
| height_iff | 1517–1526 | 4r ≤ h exactly when 4⁵p⁴ ≤ n⁴σ. The printed 4p ≤ nσ misses a power of σ and a constant. |
| width_iff | 1526–1535 | h ≤ w exactly when n⁴σ⁶ ≤ p⁹. |
| identities | 1467–1509 | (hw)³r² = p³, h³r⁵ = σ³, h²w = nr, (h²w)¹⁵ = (n⁴pσ)³r⁵. Thus the ideal edge scale h²w/r^(1/3) has fifth power n⁴pσ. |

The earlier [length_incompatible](ReachabilityPreservers/Parameters.lean) shows that ℓ = ⌈h/r⌉−1 violates 3ℓr < h whenever 4r ≤ h. In the opposite regime the family zero_length can yield ℓ = 0 even with arbitrarily large slack in 4p ≤ nσ. The repaired proof takes the height from a positive integer layer count and treats short scales separately.

## The intermediate source estimate, lines 1471–1497

For the [two-stage packing](verification/Torus.lean), the actual number S₀ of source nodes satisfies

    hr·card(C) ≤ S₀ ≤ 8hr·card(C).

The upper bound comes from disjoint runs. For the lower bound, each label is a signed shift of its center by at most d = ⌊(w−1)/(8r)⌋ steps. A center covers at most 2d+1 labels, and r(2d+1) ≤ w. See [sources_ge](verification/SourceTerm.lean) and [sources_le](verification/Forced.lean). In particular the order hr^(5/3) for a family of the indicated size does not generally shrink to the term O(ℓhr^(2/3)) used in the node calculation.

For t ≥ 2 the integer values n = 16t⁸, σ = 4t⁸, p = 4t¹⁰, h = 4t³, w = t⁵, r = t³ satisfy all the ideal equations and feasible ranges by exact_parameters. The printed length is three, whereas one satisfies the layer gap. Given Rich B, source_obstruction takes q = 3kB²+k+2 and t = Bq for each k ≥ 0. Use q² vectors of radius at most Bq³ ≤ t³. Then S₀ > k·3ht², so even allowing three instead of one cannot justify the intermediate source estimate. The packing itself is independent of the layer count. This comparison concerns the raw construction, whose source count need not equal σ. It leaves intact the total node order here since hr·q² ≤ h·t⁵ = σ ≤ n and the upper factor is eight. It does not refute the final theorem.

## Exact graph counts and preservation, lines 1455–1456, 1467–1470 and 1498–1511

[Forced.lean](verification/Forced.lean) uses the actual extended paths of Lemma 5. Under the integer conditions in lines 1154–1156 the counts before padding are

    requests = hw·card(C)
    vertices = S₀ + hw(ℓ+1)
    edges = hw·card(C)·(ℓ+1).

Rigidity makes the endpoint demands distinct. A source and a start identify the access arc's direction because members have the same direction. A grid arc determines its direction since the coordinates cannot alias modulo h,w. The two kinds of arcs are disjoint. Any witness walk in a preserving subgraph is also a walk in the full graph. Lemma 5 identifies its whole vertex sequence. retained recovers every access and critical arc, and forced proves that the subgraph equals the graph.

transfer relabels the finite support injectively and pulls a proposed preserver back using a left inverse. The earlier pad fills unused space with isolated vertices, enlarges the allowed source set and inserts distinct extra requests up to capacity. Exact counts refer to the allowed set of σ sources and p requests in S × V. A source may be unused, and a padded request may be unreachable or reflexive. The lower bound needs only the original reachable demands.

## Rounding and boundary cases

[TorusScale.lean](verification/TorusScale.lean) chooses q with n(Bq)¹⁰ ≤ pσ < n(B(q+1))¹⁰. For q = 0 a chain forces n−1 edges. When q ≥ 1 and 64p > nq² the bipartite construction forces at least p/9. Otherwise use

    ℓ = ⌊nq²/(64p)⌋,   r = Bq³,   h = 4ℓr,   w = ⌊p/(hq²)⌋.

We have 1 ≤ ℓ and 64ℓp ≤ nq² ≤ 128ℓp. The range and the lower bracket imply n²(Bq)¹² ≤ p³. Hence h²q²p² = (4ℓp)² B²q⁸ ≤ n²(Bq)¹² ≤ p³, which ensures 3ℓr < h ≤ w. The width floor now gives hwq² ≤ p ≤ 2hwq².

Twice the source allowance times p equals 64ℓp B²q⁸ ≤ n(Bq)¹⁰ ≤ pσ. Twice the grid size times q² is bounded by 2(ℓ+1)p ≤ nq². The grid and the sources therefore fit together even at σ = n. The forced count m = hwq²(ℓ+1) satisfies nq² ≤ 256m. In all three branches n(q+1)² ≤ 2304m. The upper bracket gives n⁴pσ ≤ (B²n(q+1)²)⁵. Finally lower_rp transfers the exact witness to any finite vertex type of cardinality n. The result torus_fifteen is conditional solely on Families and the displayed domain assumptions.
