# Correction ledger · arXiv 1812.05778v2

Greg Bodwin approved both entries on 29 December 2026. They apply to this private Lean companion for the [1 June 2019 version](https://arxiv.org/pdf/1812.05778v2). The source PDF is unchanged. The Lean proof files implement both decisions at checkpoint `bf072e111205030696d6d8720021dfe25c97f9a6`.

## 1 · Theorem 1, p. 2 · approved

**Printed form** For either greedy output, the edge count is O(f² b(n/f,k+1)), where b(N,g) maximizes the number of edges on N vertices of girth greater than g.

**Approved form** Interpret the vertex argument as **max{2, ⌊n/f⌋}**. For every finite simple undirected input with nonnegative real weights and integers k,f ≥ 1, every valid tie order in either fault model gives

```text
|E(H)| ≤ 36 f² b(max{2, ⌊n/f⌋}, k+1).
```

This equals the floor convention for n ≥ 2f. At f = n ≥ 2 the literal b(1,k+1) is zero, yet a unit-weight clique needs an edge even for zero realized faults. The minimum argument of two handles that dense regime. For f > n the upper bound remains valid. The formula with n/f requires positive f.

[Both outputs and all orders](VFTSpanners/TieOrders.lean) · [Literal obstruction](VFTSpanners/Rounding.lean) · [VFT](VFTSpanners/PaperTheorem.lean) · [EFT](VFTSpanners/EdgeMain.lean)

## 2 · Edge-blocking limitation, p. 3 · approved

**Printed construction** A Cartesian product of a high-girth base with a biclique is supposed to allow blocking pairs formed by incident edges projecting to one base edge. With an edge in each factor, the Cartesian product contains a square and no such pair. This fails for the required cycle threshold k+1 ≥ 4.

**Approved construction** Use an **independent vertex blow-up**. Take t = max{1, ⌊f/2⌋} independent copies of each base vertex. Join all t² pairs between the two copy sets of each base edge. Use exactly the stated distinct incident pairs over a common base edge. Each lifted edge has at most 2(t−1) ordered partners. Arbitrary high girth suffices for blocking. Choose a base attaining b to obtain the edge lower bound.

For every n,k and f ≥ 1 an extremal base on ⌊n/f⌋ vertices and isolated-vertex padding give exactly n vertices, f² b(⌊n/f⌋, k+1) ≤ 9|E(H)| and |B| ≤ f|E(H)|. With n ≥ 2 and 1 ≤ f ≤ n the same inequalities hold with the approved max-2 argument by using two clusters when necessary. This is a limitation on what the blocking-set property can imply. It does not assert that H is a greedy output.

[Square and replacement diagram](SourceReview.md) · [Exact blocker characterization](VFTSpanners/Cartesian.lean) · [Arbitrary n](VFTSpanners/ExactLimitation.lean) · [Rounded version](VFTSpanners/Rounding.lean)

## Preserved results

Algorithm 1, Definitions 1–3, Lemmas 3 and 4, the edge-blocking analogue, and both Corollary 2 estimates retain their mathematical content. The vertex query uses surviving endpoints. For stretch 2r−1 and r,f ≥ 1 the bound for either model is 72 n^(1+1/r) f^(1−1/r). The [statement map](../docs/statement-map.md) records the proof chain and the [source review](SourceReview.md) explains notation and the exact eager-query count. No other substantive correction was introduced.
