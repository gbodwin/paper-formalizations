# Which fault budgets can the lower bounds cover?

[The v1 preprint](https://arxiv.org/pdf/2102.11360v1) makes two related claims with different answers. The following table applies to finite simple graphs, k = 7 and stretch 13. Write N for the **final** number of vertices and f for the number of allowed edge failures. Assume N ≥ 2, f ≥ 1 and N ≤ (Cf)¹¹ with one fixed positive integer C. This last condition expresses the asymptotic lower threshold f = Ω(N^(1/11)) up to an integral constant.

| Source statement | Required lower bound on every spanner | Necessary and sufficient upper range on the same family |
|---|---|---|
| B.1, L888–895 | Ω(f^(3/7) N^(8/7)) | f = O(N²) |
| 2.1, L397–399, invoking the k > 2 expression at L163–177 | Ω(f^(3/7) N^(8/7) + fN) | f = O(N) |

The earlier exact-size theorem covered both terms for N ≥ 2²⁹ and 2 ≤ f ≤ N. The two lower thresholds there do not remove any asymptotic tail for fixed C. Its upper cap omitted budgets above N, including the entire superlinear to quadratic range relevant to the first term. [Sharp.lean](PartialEFT/Sharp.lean) fills that gap and proves necessity. The original statement supplies no explicit upper cap. A literal assertion for all arbitrarily large budgets is false.

## Quantifiers

Let R be **any** specified set of pairs (N,f) satisfying the domain above. The Lean predicate `Achieves N f P` asks for a unit-weight graph of order exactly N such that every f-EFT 13-spanner with m edges satisfies P(m). The order of choices is essential.

* `sharpB1` proves that there exists a constant A with f³ N⁸ ≤ A m⁷ on graphs for every pair of R if and only if some B bounds f by BN² throughout R.
* `sharp21` proves that there exist A,D with both f³ N⁸ ≤ A m⁷ and fN ≤ Dm on the same graph for each pair if and only if some B bounds f by BN throughout R.

In each statement the constants precede the pair, the graph may depend on the pair, and the graph precedes the spanner. The two simultaneous lower bounds imply the sum bound up to a factor two because the sum is at most twice the maximum. Constants can depend on C and on the fixed upper factor B. A different C chosen afresh for each N would defeat the stated growth hypothesis.

For an infinite family take R unbounded in N. For example f=N² at every N≥2 achieves B.1, while f=N at every N≥2 achieves both terms. For a particular budget function use the pairs (N,F(N)) on a tail or the desired subsequence. No monotonicity of F is needed. A claim only on a subsequence requires the caps there. The general equivalences allow finite R as well and make no assertion that an arbitrary input relation is infinite. The earlier `lower21` still constructs unbounded orders by choosing a scale before f and letting the order depend on both.

## Sufficiency

Set K(C) = 4³(16·loss(C))⁸ + 6⁷(2²⁹+C¹¹+1), where loss(C) = (4C)¹¹ + 2²⁶. The theorem `saturated` gives one graph for every input in the domain with

    min(f,N²)³ N⁸ ≤ K(C) m⁷
    min(f,N) N ≤ 6m.

This is a corrected, capped version of the claims, proved uniformly including arbitrarily large budgets. Both right-hand edge requirements stop growing at order N². The proof has three cases.

1. For 2 ≤ f ≤ N and N ≥ 2²⁹ use the previously checked `Suzuki.Return.exact_lower`. No incidence argument changes.
2. If f ≤ N and either N < 2²⁹ or f = 1, use a complete bipartite graph with smaller part min(f,⌊N/2⌋). Any missing edge can be forced by deleting the other edges at its endpoint of low degree. Thus m ≥ fN/6. Since f ≥ 1 and N ≤ 2²⁹+C¹¹+1 in this case, f³ N⁸ ≤ (fN)⁷(2²⁹+C¹¹+1). This explains the coefficient in `small_order` and removes both lower cutoffs. N=1 must be excluded because the only simple graph has no edges.
3. When f>N take the same rectangle at budget N, which has balanced sides. Every spanner valid at f is valid at N because the fault subsets tested at N form a subcollection. Thus m ≥ N²/6. Since min(f,N²)³ N⁸ ≤ N¹⁴, this suffices for both capped bounds.

If f ≤ Bx, then f ≤ (B+1)min(f,x). Take x=N² to remove the first cap at a cost of (B+1)³ in its powered inequality. When f ≤ BN, use x=N for the second cap and observe that the first cap can also be removed because N ≤ N². These arguments keep the same graph. The earlier exact-order and quartic witnesses remain available with their smaller constants.

## Necessity and counterexamples

The full graph is always a valid spanner of itself at stretch 13, including for disconnected pairs and for f greater than the number of edges. The proof of `capacity` uses this witness, which rules out vacuous lower bounds. Edge labels inject into ordered endpoint pairs by simplicity, so the full graph has at most N² edges. The looser bound suffices.

* Applying the first inequality to that graph yields f³ N⁸ ≤ A N¹⁴. Cancel N⁸ to get f ≤ (A+1)N². The choice f=N³ violates this upper range for unbounded N.
* Applying the linear inequality yields fN ≤ D N², or f ≤ DN. At f=N² the linear term would demand order N³ edges. On this same family the first term is exactly of order N² and the balanced rectangle achieves it.

The converses concern the upper limits of the two ranges within the given lower-growth hypothesis. They make no claim that the threshold f = Ω(N^(1/11)) is itself necessary.

## Review and checks

A separate Codex reviewer read the new proof and the pinned v1 statements. The reviewer checked the quantifiers, the direction of fault monotonicity, feasibility of the full graph and the difference between a tail and an unbounded subsequence. A naming collision with an older coefficient was resolved as `sizeFactor` before the final combined check. This was an independent mathematical source review by an AI system. No human sign-off is claimed.

The independent [rectangle check](verification/sharp_test.py) tests every proper candidate subgraph of the relevant complete bipartite graphs on 2 through 8 vertices. It explicitly removes incident edges and computes reachability. It also checks integer boundary cases and the two obstruction families. See [test results](verification/sharp_test.log). The finite checks supplement the universal proofs. The [dependency inspection](verification/Dependencies.log) checks that both equivalences use the old exact-order proof, the new bounded case, the large-budget construction and the full-graph converse. The [signature dump](verification/Statements.log) shows the exact quantifiers.
