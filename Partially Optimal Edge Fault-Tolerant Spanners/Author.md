# Author correction crosswalk · arXiv 2102.11360v1

This crosswalk follows the approved corrections to the [versioned preprint](https://arxiv.org/pdf/2102.11360v1). The source pin covers the numbered text from two matching PDF reader extractions. The [statement map](Map.md), [overview ledger](Ledger.md), [review](Review.md) and [complete index](verification/crosswalk.json) describe coverage across all sections. Line numbers below refer to that extraction. The eight notes in [Repairs.md](Repairs.md) include conventions and boundary clarifications in addition to the four approved items.

| Source | Approved reading | Checked entry points |
|---|---|---|
| §4.1, L487–509 | Keep equitable splitting and bound the number of added vertices. Preserve the maximum on a simple subcycle of the projected trail. | Graph.prune_both, Splits.projects, Projects.subcycle, Projects.strong, degree_normalization |
| Lemma 4.4, L542–613 | Retain the exact sampling probability. Use expectation and a pointwise path bound. | Graph.sampled_strong, three_mean, alpha_bound, two_mean, lemma44_direct |
| B.2 and B.3, L900–903, 924–946 | Distinct vertices of a polygon on **both** sides of the incidence graph. | Incidence.Polygon, polygon_iff, theoremB2, fullB3 |
| Theorem 2.1, L163–177, 397–399 | Evaluate the budget at the final order N. Use 1 ≤ f ≤ N and the stated lower growth condition. | Incidence.all_orders, Witness, sharp21 |

## §4.1 and transfer back to the original graph

Let m denote the number of input edges, n the positive vertex count and f the blocking budget. [AuthorPrune.lean](PartialEFT/AuthorPrune.lean) sums appearances as either member of a block. The total is at most 2fm. At most half the edges have load at least 4f. Lean removes all edges above or at that **initial** threshold together. The paper describes repeated deletion using current loads. The two processes can keep different edges. Both have the required size guarantee because loads only decrease, and every cycle in what remains still has its original witness. The proof passes parameter 4f to both the counting and dispersion lemmas.

Write x for the retained edge count and d₀ = 2x/n. [Bisect.lean](PartialEFT/Bisect.lean) implements each equitable split. At degree δ ≥ 4d₀ it assigns exactly ⌊δ/2⌋ incident edges to a fresh vertex and the rest to the old one. It also proves the other stars do not change. Vertex labels project back, all edge labels persist, and projection preserves both endpoints. Looplessness and simplicity follow from the original graph. Splits records the actual sequence including the degree check at each step.

[NormalizeDegree.lean](PartialEFT/NormalizeDegree.lean) fixes d₀ at the start. If d₀ ≥ 1 then both children reach d₀ since ⌊δ/2⌋ ≥ 2d₀ − 1 ≥ d₀. Each step increases the number of vertices at or above d₀ by at least one. Their count is at most n by the degree sum 2x. Thus at most n steps occur. The final order w satisfies n ≤ w ≤ 2n, and every degree is below 4d₀ and hence below eight times the new average 2x/w. The construction is used only in the dense case.

[SplitCycle.lean](PartialEFT/SplitCycle.lean) cuts a new short simple cycle at its last edge e in the common order. Simple.trail proves that the detour has no repeated edge, even with both orientations allowed. Every detour edge precedes e. Projection therefore gives a closed trail with the very same list of distinct labels. Deleting closed portions of the projected detour gives a simple path between the endpoints of e using a sublist of the detour. The endpoints are distinct, and edge uniqueness rules out a different one-edge detour. Closing by e gives a simple cycle no longer than the new cycle. Its maximum is e. Its strong blocking pair (e,b) has b on that sublist, so b also occurs on the new cycle. This proves the needed direction of preservation. Splitting can destroy old cycles. The reverse implication about individual cycles would be false.

For the original m, [theorem41_split](PartialEFT/AuthorRoute.lean) uses the sparse alternative m ≤ 256knf. Otherwise x ≥ m/2 > 128knf. In particular d₀ ≥ 1, and x ≥ 16kw(4f) even after all splits. This verifies the density threshold at the **new** order. If the starting graph satisfies the earlier density test but becomes too sparse after normalization, the same additive alternative already pays for it.

## Lemma 4.4 with the exact probability

In this paragraph n,m,f denote the parameters at the counting step. Set K = kn. The density condition d = 2m/n ≥ 32fk is m ≥ 16Kf. Each edge independently receives one of m equiprobable colors and survives if its color belongs to a fixed set of 4K colors. The probability is exactly p = 4K/m = 8k/d. Positive n,k,f guarantee a nonempty sample space and 4K ≤ m. [Rate.lean](PartialEFT/Rate.lean) counts colorings for a fixed set of j distinct edges. Its survival frequency is pʲ. Every expectation inequality is checked after multiplication by the positive number of colorings.

* L552–586. The surviving set H′ has expected size 4K. Its surviving pairs B′ still form a strong blocking set by [sampled_strong](PartialEFT/AuthorSides.lean). Each pair survives with probability p², so the expected pair count is at most mf p² ≤ K.
* L587–594. Remove the set of first members of the surviving pairs, with duplicates counted once. Pointwise, |E(H′)| ≤ |E(H″)| + |B′|. Thus E|E(H″)| ≥ 3K. [DirectMean.lean](PartialEFT/DirectMean.lean) uses no concentration inequality.
* L595–598. The intermediate lemma applies to every outcome in the form α(H″) ≥ |E(H″)| − K. There is no surviving block inside H″. The exact census counts edge lists of unblocked alternating trails and remaining_iff identifies its restriction to each subgraph. Hence Eα(H″) ≥ 2K, even though some outcomes may be sparse.
* L599–613. Every trail counted in H″ survives in H′. A trail of length k has k distinct labels. Thus α(H)pᵏ ≥ Eα(H″) ≥ 2K. [AuthorCount.lean](PartialEFT/AuthorCount.lean) filters any supplied cover down to actual paths and uses Good.simple to exclude repeated vertices. The resulting inequality is 2K mᵏ ≤ |cover|(4K)ᵏ. An edge list with a single label can identify both orientations. Counting such lists only once still gives the required lower bound. In the dispersion step the endpoints are fixed.

## The two complete upper-bound proofs

[Graph.both_split](PartialEFT/AuthorRoute.lean) and [Graph.both](PartialEFT/Exponents.lean) use the same graph, ordering rule, actual fault budget f, stretch 2k−1, exact scan and metered polynomial scan. The latter proof uses lighter-member pruning, no splitting and the earlier one-color estimate. The former uses both-role pruning, equitable splitting and the exact rate above. The [dependency check](verification/Dependencies.lean) follows proof bodies and tests both inclusions and exclusions. It checks that both routes reach executable correctness, cost and dispersion, and that neither upper proof calls the other counting route.

For the split route the dense part of Theorem 4.1 is mᵏ ≤ (48k²)ᵏ n^(k+1) (8f)^⌊k/2⌋. The printed comparison Printed n m k f c is the disjunction

    m ≤ 32knfc
    or
    m^(2k) ≤ (2304 k⁴ c)^k n^(2k+2) f^(k−k%2).

The constants are c = 8 for 1.4 and c = 16k for 1.6. Taking positive 2k-th roots gives the exact odd and even f exponents, respectively (k−1)/(2k) and 1/2. The coefficients give O(k²) and O(k^(5/2)) in the dense term and O(k) and O(k²) in the additive term. This scaling affects edge bounds only. In particular the executable scan still works against every set of up to f failures, including ties in the weights, and has the verified bound 64(|A|+|L|+1)⁶ in the stated list and comparison cost model. The [original alternative](PartialEFT/Exponents.lean) retains its sharper numerical constants.

## B.2, B.3, B.1 and 2.1

A polygon of size j uses j different points and j different connecting lines. In the bipartite incidence graph, traversing them alternately gives a simple 2j-cycle. Cutting one incidence yields the simple bypass used in [Polygon](PartialEFT/Octagon.lean). Conversely closing that bypass gives distinct vertices in each class. [polygon_iff](PartialEFT/AuthorSides.lean) proves that excluding all such polygons for 2 ≤ j ≤ 7 is equivalent to Girth16, also covering non-simple bypasses by reduction. A repeated connecting line would already spuriously count two points on one line as a 2-gon. The uniform family, both point and line size estimates and both degree estimates are proved as explained in the [geometry review](Return.md). No Ree–Tits existence assumption remains.

For L948–1010 take a scale q and fixed comparison factor c with FullData q c, and q ≤ f. The positive copy counts a = ⌊√(f/q)⌋ and b = qa satisfy qa² ≤ f ≤ 4qa². Let n be the **original point count**, X and Y the two copied side sizes, N = X+Y and M the copied edge count. [copied_counts](PartialEFT/AuthorSides.lean) proves both comparisons in each of the following estimates, before any padding or selection.

| Quantity | Two-sided order | Integer power used |
|---|---|---|
| X and Y separately | Θ(n^(21/22) f^(1/2)) | 22 |
| M at the point count | Θ(n^(12/11) f) | 11 |
| M at the final order | Θ(f^(3/7) N^(8/7)) | 7 |

In particular f³N⁸ ≤ 4³(2c)⁸ M⁷ and M⁷ ≤ c¹⁴ f³N⁸. The sibling fault set has size ab−1 ≤ f. Projection rules out every bypass of length at most 14, so even stretch 14 forces each copy. Theorem 2.1 uses stretch 13. [Incidence.all_orders](PartialEFT/Sharp.lean) covers each exact N ≥ 2 and 1 ≤ f ≤ N with N ≤ (Cf)¹¹ for fixed positive C. Its witness forces the full graph and both lower terms on the same graph. Constants depend only on C. The [sharp range analysis](Scope.md) also records the extensions beyond this approved domain and the corresponding obstructions. The Θ estimate for raw copies need not hold after selecting a denser graph to supply the linear term.

## Audit status

The [overview ledger](Ledger.md) addresses the other internal assertions and separates the hypothetical structural bound, background results and Conjecture 1.5. The source review found no further missing original theorem under these readings. An independent Codex reviewer examined the new proofs against v1, including the density transfer, exact expectations, budget scope and both directions of the raw estimates. This was mathematical review without independent Lean execution or human sign-off.

The [finite controls](verification/author_test.py) separately test the hub example under all ordered equal partitions, repeated dense splitting, correlated pair survival, the pointwise path bound and boundary rounding. Their [output](verification/author_test.log) supplements the [strict proof replay](verification/final.log). The original 67 proof modules are preserved byte for byte. This package records mathematical corrections approved for the formalization. It does not change the cited preprint or authorize publication.

The [reader index check](verification/source_coverage.log) covers L0–1073, including references, illustrations and page markers, and matches all 28 numbered headings against their source ranges. The text at L473 completes a reference to Theorem 1.6. Its actual statement is at L243. This index test makes no mathematical inference from matching a heading.
