# Source review and exact finite statements

The source is [Bodwin and Patel, arXiv 1812.05778v2, 1 June 2019](https://arxiv.org/pdf/1812.05778v2), pp. 1–3. The original [statement map](../docs/statement-map.md) describes the 21-module proof package on [the VFT completion branch](https://github.com/gbodwin/paper-formalizations/tree/943cad9af50ae3b05d6c1728e0f0447141d5069c). The following results extend it. All declaration names below are in `VFTSpanners`.

## Two approved corrections and their original obstructions

**The last paragraph on p. 3.** Take the base graph to be a single edge ab. It has no cycles. Take f = 4 and a biclique on two vertices i,j. For k ≥ 3 the blocking set must meet every square.

```text
        Cartesian product                Independent blow-up

      (a,i) ────── (b,i)                (a,i) ────── (b,i)
        │            │                      ╲      ╱
        │            │                        ╳
        │            │                      ╱      ╲
      (a,j) ────── (b,j)                (a,j) ────── (b,j)

      2 lifts of ab, disjoint           4 lifts of ab
      0 eligible ordered pairs          8 eligible ordered pairs
```

The crossing in the right diagram is not a vertex. On the left, vertical edges project to a single vertex. In fact, in every Cartesian product, once the common endpoint and projected base edge are fixed, the other endpoint is forced. Therefore the proposed pair set is empty. Whenever both factors have an edge the product contains a square. The formal proofs are `cartesian_pairs_empty` and `cartesian_obstruction` in [Cartesian.lean](VFTSpanners/Cartesian.lean).

The right diagram uses the vertex-copy operation in [reference 9, p. 9](https://arxiv.org/pdf/1710.03164#page=9). The cited proof uses a ceiling for its copy count. Here the recovered construction uses the paper's floor for f ≥ 2. In `blowup_pairs_exact` the generated pairs equal the set of **all** distinct incident lifts of the same base edge. The original `blowupBlockingPairs_isBlocking` and `blowupBlockingPairs_card` then apply. The limitation concerns graphs admitting blockers. It gives no lower bound on the output of EFT greedy itself.

**Theorem 1 at f = n.** The exact ratio n/f equals one. Every simple graph on one vertex has zero edges. Consequently no constant can make the literal expression an upper bound on all inputs with this fault budget. Even the empty fault set forces a walk between any two distinct vertices of the input clique.

```text
     input Kₙ, unit weights, n ≥ 2           extremal graph on n/f vertices
            u ───── v                                      •
       a surviving pair needs a walk                 b(1,k+1) = 0
```

[Literal dense obstruction](VFTSpanners/Rounding.lean) proves this for both actual greedy outputs, every n ≥ 2, every integer stretch k ≥ 1 and every natural multiplier C. The right side vanishes for real multipliers as well. The recovered finite theorem uses max(2,⌊n/f⌋). For n ≥ 2f this equals ⌊n/f⌋. The max-2 convention makes precise the paper's separate dense-case argument. Both corrections are [approved for this companion](Corrections.md).

## What the extension proves

| Source | New check |
| --- | --- |
| Algorithm 1 and Theorem 1 | [all_orders](VFTSpanners/TieOrders.lean) quantifies over every sorted permutation of the actual input edges. It gives subgraph, weighted stretch, and the recovered bound with constant 36 simultaneously for both fault models. Recursion processes the tail first. |
| Corollary 2 | [all_orders_corollary](VFTSpanners/TieOrders.lean) gives the two real-power estimates with constant 72 for every such tie order. |
| Lemma 4 | [lemma_four_ceiling](VFTSpanners/Ceiling.lean) uses exactly ⌈n/(2f)⌉ vertices and retains at least m/(12f²) edges for positive f and n > 4f. The finite range contains the eventual regime f = o(n). |
| Last paragraph | [edge_blocking_limitation_all_n](VFTSpanners/ExactLimitation.lean) constructs an actual graph on Fin n for every n,k and f ≥ 1, with f² b(⌊n/f⌋,k+1) ≤ 9m and at most fm ordered pairs. [limitation_rounded](VFTSpanners/Rounding.lean) matches the max-2 convention for n ≥ 2 and 1 ≤ f ≤ n. |
| Runtime remark | [Exhaustive.lean](VFTSpanners/Exhaustive.lean) implements the eager fault enumeration. It proves membership, uniqueness, length, and equivalence to both greedy coverage predicates over the eligible universe. |

The original 2018 lower bounds, historical comparisons, girth conjecture and open questions are external background. The original paper's n and m are interchanged in one sentence on p. 3. The proofs use n for vertices and m for edges throughout. Blocking pairs in Lemma 4 retain the vertex-first order of Definition 3.

## Cross-check of the mathematics

For the ceiling proof write r = ⌈n/(2f)⌉. Conditional on both endpoints surviving, the chance that a specified third vertex survives is (r−2)/(n−2) ≤ 1/(2f). Thus at least half the expected number of sampled edges remains after the union bound on deleted edges. Since r ≥ 3, r−1 ≥ 2r/3, so the probability of retaining both endpoints before deletion is at least 1/(6f²). Combining yields 1/(12f²). The Lean proof uses integer identities, with no division by a vanishing sample count.

For the lower example let m₀ = ⌊n/f⌋ and t = max(1,⌊f/2⌋). A base maximizer on m₀ vertices has m₀t ≤ n copies. Add isolated vertices to reach exactly n. A cycle in the padded graph lifts back to a cycle before padding, so the blocker set needs no extra entries. The inequalities 3t ≥ f and 2(t−1) ≤ f give the factor 9 and the blocker budget. For the rounded version when m₀ < 2, take two clusters of size ⌊f/2⌋. They fit because f ≤ n. The condition n ≥ 2 excludes the degenerate one-vertex graph.

An independent cycle argument checks the role of the copied edges. Project a short cycle to the base. Its edge support must form a forest, since a cycle there would be no longer than the original walk. At a leaf, entering and leaving use the same base edge. The original cycle uses distinct incident lifts at that point. This also explains exactly why an edge inside a Cartesian fibre breaks the argument.

For a test of edge uv the eligible vertex universe excludes u and v. The eligible edge universe can contain all input edges except uv. Intersecting any larger fault set with this universe preserves avoidance by walks in the current graph for surviving uv. For q eligible labels the executable list length is the sum of binomial coefficients up to min(f,q). For f ≤ q this lies between 2^f and (q+1)^(f+1). The lower bound counts all subsets of any f fixed labels. The upper bound counts each size j by at most (q+1)^f. This is an eager query count. The real-weight decision oracle remains a classical specification, and the paper supplies no machine-cost theorem or universal lower bound on short-circuit implementations.

**Endpoint and universe conventions.** The vertex test presupposes surviving endpoints. If a deleted endpoint gave distance infinity and such sets were permitted, a singleton fault could force every edge to be accepted. The fixed-universe product in the earlier runtime module is a counting template. The eligible labels depend on the queried edge. For a graph with n vertices and m edges, each VFT query has n−2 eligible vertices and each EFT query can use m−1 eligible input edges. High girth of the base alone proves blocking. The density argument additionally selects a graph attaining the maximum.
