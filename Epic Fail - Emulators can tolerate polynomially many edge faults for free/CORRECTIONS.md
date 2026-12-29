# Epic Fail | Corrections and scope register

Private companion C20 · Greg Bodwin, Michael Dinitz and Yasamin Nazari, *Epic Fail: Emulators can tolerate polynomially many edge faults for free*, [arXiv:2209.03675v2](https://arxiv.org/pdf/2209.03675v2), 15 November 2022.

The Lean declarations cited below are in the EpicFail namespace. The companion includes a statement map, proof source, reproduction scripts and verification logs. The main upper bounds survive the corrections. The lower bounds need the fault ranges stated below.

## Algorithm 1 and Lemma 3.2 | counterexample checked in Lean

Section 2.1 requires the candidate to survive. The printed test in Algorithm 1 omits this condition. On the literal test, take the 12-vertex, 20-edge, unit-weight complete bipartite graph with sides of sizes 2 and 10. Set f = 2 and k = 3. For each candidate, fault both edges incident to its degree-two endpoint. Its updated distance to the other endpoint is infinite for any current emulator. The literal algorithm inserts every edge, irrespective of processing order.

Any two degree-two vertices determine a four-cycle. At its last edge, a double block must involve two different partners. At most one partner has the same degree-two endpoint as that last edge. Thus a block connecting the two distinct degree-two vertices is necessary. That block determines which pair it serves. The 45 pairs need at least 45 blocks, above the promised 40. See Fan.output, Fan.count and Fan.literal_counterexample. Pairs.equivalence verifies that reversing the representation to literal unordered blocks preserves existence under any block budget. Pairs.failure gives the same counterexample in that representation. Theorem 3.1 still holds. This counterexample does not disprove either main existence theorem.

The repair restores the restriction already stated in §2.1. There is no need to assume all faults precede the current edge, as the text of §3.2 does. Use the full witness for the distance test and intersect it with the previously accepted edges only when forming blocks. The repair is proved in algorithm_one_blocks.

## Section 5 | proof detail checked in Lean

Different paths could a priori use the same middle edge in opposite orientations or intersect in opposite internal positions. A triangle argument excludes those crossings using the forbidden endpoint and the highest ranked middle edge. See Three.no_cross. The selected orientation used for counting also makes the middle edge and endpoint pair sufficient to identify a path.

## Section 6 | short-trail repair checked in Lean

In Lemma 6.3 the absence of a common suffix does not by itself show that appending the last edge yields a simple path. The Lean argument permits repeated vertices in Lemma 6.2. The absence of a shared final edge and simplicity of the first path suffice to give an edge-simple trail. Chain unblocking leaves the extension with at most one outgoing block per edge. The count then holds without needing vertex simplicity of the extension.

For an arbitrary second length L₂ the Lean statement retains the maximum degree D. Replacing it by a bound C d in terms of the average degree d introduces a factor C^(L₂−1). This recovers the average-degree statement for each fixed L₂ and uniformly for applications with L₂ bounded by k. No uniformity over unbounded L₂ is asserted.

In §6.2 the inference from i ≤ m to the displayed upper bound on a power of d has the inequality direction reversed. Forced.lean proves that i = m in that case. A proper shared end segment would put an endpoint of the chosen blocked edge strictly beyond the middle edge on the first path, violating chain unblocking. The proof uses the marked endpoint on each side, with the same exclusion from simplicity if the marked edge is the middle edge itself. The two coincidences together would give identical vertex sequences. Positions.lean uses this repair to establish the two separate counting terms. The first bullet in the prefix count also needs to test prefixes. The final bound maintains the fixed-k exponents. Odd.tight_power keeps the dispersion constant inside the final root, and Review.one_four_poly proves the polynomial dependence on k claimed after Theorem 1.4.

## Four searches in Lemma 7.1

Definition 8 and Lemma 7.1 appear on [page 20 of v2](https://arxiv.org/pdf/2209.03675v2#page=20). We write J for the edge set, F ⊆ J for the proposed cut, u and v for the terminals, t for the long cutoff and ℓ for the short cutoff. A path of length at most t needs at least one hit. A path of length between two and ℓ inclusive needs at least two. The Lean program uses natural cutoffs ℓ ≤ t, including the strict inequality in the paper.

**Printed step.** Search first in J minus F for a u-to-v path of length at most t. If there is none, consider a failed edge xy. Still in J minus F, compute shortest paths from u to x and y to v, then from u to y and x to v. For either orientation, the sum of the two lengths plus one must be at most ℓ. Searches cut off at ℓ suffice because a longer segment cannot pass this test. [Segments.least](EpicFail/Segments.lean) checks minimality independently of tie choices.

**Simplicity.** If a vertex occurred in both segments, the prefix of the first and the suffix of the second would give a walk avoiding F of length at most ℓ−1. That walk could itself repeat vertices. The Lean proof propagates reachability along it to obtain a simple path within the first search budget, contradicting the initial failure. Consequently the two segments are disjoint. Their concatenation through xy is simple and has exactly one hit. Conversely, a violating short path left after the first search must hit F exactly once. Splitting there gives two clean segments. Shortest replacements in the same orientation have total length no larger. See [Segments.splice and Segments.split](EpicFail/Splice.lean).

**Counterexample and minimal repair.** Take only the edge uv, put it in F and use t = 3, ℓ = 2. The first search fails. Both segments in the forward orientation have length zero, so the printed test returns the one-edge path. It meets its long demand and has no short demand. [Segments.direct_example](EpicFail/FourSearch.lean) checks the raw return, repaired return and feasibility. Segments.raw_hit proves the joined path has length at least two exactly when xy differs from uv. The repair skips uv as the exceptional edge in the short check. A genuine simple short violation cannot use that edge. [Segments.missing](EpicFail/FourCost.lean) proves the guard leaves the candidate scan unchanged in Algorithm 2, where uv is missing.

**Scope.** For distinct terminals, a full vertex list and F ⊆ J, Segments.same_verdict proves that the repaired four-search rule and C18's retry rule give the same feasibility decision. The retry rule restores one exception and removes the direct edge. Different witnesses may lead to different greedy histories. C19 neither replaces the solver in Algorithm 2 nor changes the main theorems. In Lemma 7.3, intersecting a witness from the input with the current graph preserves every path intersection, as checked in expensive_accept.

Segments.inspections bounds BFS table inspections by (4m+1)(2n²(n+1)+n+1) for a list of m failed edges and a full vertex list of length n. This bound excludes list concatenation, lengths, finite-set implementation and bit costs. The complete comparison-model estimate later in this register applies to the earlier list implementation.

## Lower bounds | parameter range and rounding

A uniform lower bound proportional to nf for unbounded f is impossible because the original graph itself is an emulator and has at most n(n−1)/2 simple edges. Theorem 8.1's regular graph prescription also has parity and integrality issues. The explicit saturated lower_all statement avoids these. For 1 ≤ f < n the asserted order of growth follows. The same obstruction applies to the n^(3/2)√f lower bound in Theorems 1.6 and 8.2. If f/n tends to infinity, dividing by n² leaves √(f/n), which is unbounded while the original graph itself has at most n(n−1)/2 edges. Review.oversized checks the contradiction using the weaker n² cap. The separate oversized_simple theorem in examples/AuditChecks.lean explicitly requires simplicity and returns a simple subgraph witness.

## Section 8.2 | repair checked in Lean

Blowing up a base edge into a complete bipartite graph creates four-cycles for cloud size at least two. The cited girth property in Claim 8.3 must be applied to the base graph with a separate analysis of projections that backtrack. Writing d for the cloud size, the first fault group excluding the candidate contains 2d−2 edges. The paper uses f for this local size and 4f for the fault budget. The counting argument also interchanges the names of the two charged sets, and the second group needs the corresponding different-cloud restriction for its charging rationale. The repair in Cloud.lean uses the same restriction on both sides. Cloud.Thin formalizes the fact that vertices from different clouds have common neighbors in at most one cloud. This forces every alternative three-step walk to project to a repeated cloud, which the initial faults prevent. The two-hop argument also needs to exclude immediate backtracking through the candidate. Short.three checks whether the last shortcut exists in the emulator, even if that edge survives in the input. Summing the two oriented charges gives the stronger finite conclusion E.card ≤ 6 H.card. Theorem 8.2 survives for 1 ≤ f < n, with rounding and padding proved internally. The upper bound in Theorem 1.6 needs positive f, since f = 0 would make its displayed expression vanish.

## Appendix A | sparse input exception checked in Lean

An n-vertex graph with one edge has average degree 2/n and admits an empty double-blocking set. Given fixed positive comparison factors 1/L and U, take n > 2U. Any degree at least (2/n)/L is positive, while any degree at most U(2/n) is less than one. A nonempty graph cannot satisfy both. Appendix.sparse_counterexample proves this finite obstruction to the unrestricted degree comparison. First handle the sparse regime by the linear term in the target bound, then perform any needed normalization only at sufficiently large degree. The stretch-five proof here avoids the claimed normalization entirely.

For nonempty vertex sets with at least as many edges as vertices, Odd.normalization proves a dense-input repair. Each retained edge has at most 2f partners after repeated deletion. Split high-degree vertices before peeling, then pass to the active vertex subtype. The cleaned graph has between n/8 and 3n vertices, retains at least one quarter of the original edge count, and has all degrees between 1/24 and 1 times the original average. The proof checks the block condition after splitting using a simple cycle through the projected latest edge. The two bullets of A.1 are read as conditions on the output graph and output blocks.

## Definition 4 and §1.3 | fault weights and free exponents

Lean checks that canonical distances give the best noncontracting choice on a fixed edge set, even allowing a separate choice for every fault set. A weight can stay constant. On a triangle with lengths 1, 1, 2, deleting the side of length 2 leaves its endpoints at distance 2. On a different triangle with unit weights, the corrected greedy construction at k = 2, f = 1 processes 01 and 12 before 02. Its two-edge output tolerates one fault as an emulator. Deleting 01 disconnects vertex 0 in the output as a spanner while the input still connects it to 1. See WeightChoice.unchanged and WeightChoice.separation.

Rates.FreeAt k c quantifies over every positive integer multiplier K. A single constant C and starting size N must then work for all n ≥ N, all integer budgets f ≤ K n^c and all simple weighted inputs on n vertices. Integer multipliers dominate all fixed positive real multipliers. For k ≥ 2 the necessary inequality min(f,n−1) ≤ 8 C n^(1/k) rules out c > 1/k by taking floored powers with exponent strictly between 1/k and min(c,1). At k = 2 the stronger f ≤ (272 C)² for f < n rules out every positive exponent.

For odd k ≥ 3 the supremum lies between 2/(k(k+1)) and 1/k. At k = 3 the lower endpoint improves to 2/9. These bounds leave open both the exact exponent and attainment of the supremum. With unrestricted budgets and k = 1, the input itself has at most n² edges and satisfies stretch one for every f. Thus every exponent works. The upper endpoint 1/k for odd k needs the nontrivial range k ≥ 3 under this definition. Merely saturating usable budgets at n−1 does not bound the exponent in the quantifier.

## Definition 6 and Lemmas 4.4, 4.7 | orientation and density

A single directed chain excludes every internal block. On the path 0–1–2–3 rank 12 last and use only the block {01,23}. The two outward chains from 12 pass their separate tests even though the whole path contains the block. Conversely the directed path 0–1–2 contains no block and fails its chain test because the partner 23 meets the later vertex 2. These are Lean examples. A separate elementary converse for the two-arm test uses the same tree with leaf 4 attached at 0 and sole block {12,04}. The path 0–1–2–3 contains no block, yet the outward chain through 1 to 0 fails. Both trees have no cycle, so the cycle requirement is vacuous.

In Claim 4.3 take the deletion threshold floor(M/(2n)) for n > 0. This equals floor(d/4) and satisfies the integer hypothesis in Odd.iterative_half. Deleting isolated vertices cannot affect edge survival. For each edge, apply Odd.survives in its own rank prefix. The remaining edge set is independent of the deletion order and is the largest subgraph of that prefix with all active degrees above the threshold.

For i and j edges on the two arms let k = i+j+1. The Lean count covers i = j and both ways of rounding when k is even. It counts records with distinct vertex lists. For a fixed rounding the collision argument needs only pairs oriented with matching start and finish. Reversal interchanges the two roundings. An upper bound on all unordered meets therefore suffices even if some of them are absent from the aligned count. This gives no new even-k dispersion theorem.

With at most f partners per edge and n positive, the uniform split is M < 4n(2f+2)k or a branching count q ≥ d/16 where d = 2M/n. In the second branch there are at least n q^k ordered paths. If a meet cover has size at most α n² then d ≤ 128 n^(1/k)(1 + α^(1/(2k))). The split matters if zero faults are permitted. Odd.zero_count verifies the two-vertex boundary case. In ordinary mathematics a perfect matching on any even number of vertices has d = 1, no blocks, and no simple path of length three. At f = 0 the inequality f ≤ d/(Ck) alone cannot imply a positive multiple of n d³ paths. The sparse branch already gives the edge estimate needed in the main proof.

## Lemmas 6.2 and 6.3 | zero faults

If the counting statements are extended to f = 0, the positive powers of f cannot stand literally. Take a cycle of any length greater than six with k = 3, arbitrary edge ranks and no blocks. It is regular, satisfies the density condition and has no cycle of length at most six. Consecutive vertices s, x, t give an admissible two-edge path from s to t in Lemma 6.2. The two single edges from s and t to x give an admissible pair in Lemma 6.3. Both proposed upper expressions vanish. This elementary example is outside Lean. The Lean bounds use f+1 or max(1,f), which give the claimed powers for positive f with constants depending on k. No change to the main bounds is needed.

## Length dependence in Lemma 6.3

### The two readings

The statement on page 18 of [v2](https://arxiv.org/pdf/2209.03675v2#page=18) asks for simple paths starting at fixed s and t and ending together. The first is chain-unblocked and the second cannot be its subpath. The range permits L₁ = 0 and any L₂ ≥ 1. The assumptions of §4.1 on page 11 continue to apply.

Write i = L₁, j = L₂−1 and Δ ≤ R d, with d the average degree. [Odd.mean_legs](EpicFail/Average.lean) proves an upper bound of (i+1)[4(k+1)]^i R^j max(1,f)^i d^j, with denominators cleared. For positive f, fixed k and fixed degree comparison, this recovers the stated order for each fixed L₂ or uniformly over L₂ bounded in terms of k. This suffices for the paper's applications.

[Pack.no_uniform](EpicFail/NoUniform.lean) rules out a single constant working for all L₂. The counterexample and the corrected estimate are both checked in Lean. No position on the authors’ intended implicit constants is needed.

### A graph that satisfies the cleaning assumptions

Fix k = 3 and f = 1. For a prime q ≥ 16 put r = floor(q/8). Over the field with q elements take a bipartite Wenger graph on two copies of the triples. Join left (a,b,c) to right (z,az−b,a²z−c) for every z. Add 128 disjoint copies of the graph induced by restricting a and z to the same r-element set S. [Pack.graph](EpicFail/Pack.lean) uses one tag for the full graph and one for each element of Fin 128. Two vertices are adjacent precisely when the tags agree and the projections are adjacent in the Wenger graph.

Choosing the opposite first coordinate determines one neighbor in either direction. The full graph has 2q³ vertices of degree q. Each restricted copy has 2rq² vertices of degree r. The union therefore satisfies

* n = 2q²(q + 128r),
* M = q²(q² + 128r²),
* d = 2M/n = (q² + 128r²)/(q + 128r).

Since q/16 ≤ r ≤ q/8, the checked inequalities are q/16 ≤ d ≤ q/4 and d/4 ≤ deg(v) ≤ 16d for every v. The lower bound on d makes 1 ≤ d/(3C) possible for any fixed C > 0 by taking q sufficiently large.

Every cycle stays in one copy. Projection is injective there, and [Pack.girth](EpicFail/PackGirth.lean) excludes cycles through length six by the Wenger argument. Distinct edge ranks with the empty block set therefore satisfy Definition 5 and the per-edge partner and total block budgets.

### Counting and the quantifiers

Fix t in the full graph and put m = L₂ = floor(q/2). At each of the m steps there are at least q−m unused neighbors. Thus there are at least (q/2)^m distinct simple paths. Grouping by endpoint in the full graph gives an s with at least (q/2)^m/(2q³) paths. Each gives an ordered pair with the zero-edge path at s. [LongLegs.Pair](EpicFail/LongLegs.lean) checks simplicity of both paths, the predicate used in the upper bound, and exclusion of the second path as a contiguous subpath in either orientation. Positive length and simplicity ensure s ≠ t.

For this finite set P of pairs the normalized count satisfies

    |P| / d^(m−1) ≥ (q/2)^m / (2q³ (q/4)^(m−1)) = 2^m / (8q²).

For m ≥ 10 we have 2^m ≥ m³ and q ≤ 3m. The last expression is therefore at least m/72. [Pack.counterexample](EpicFail/NoUniform.lean) chooses q prime large enough that this exceeds any proposed A ≥ 0, both m and n exceed any given N, and the §4.1 density condition holds for the prescribed C > 0. The formal uniform estimate is deliberately restricted to this admissible special case. Its failure disproves the stronger uniform reading across all allowed inputs. The fixed-length main results are unchanged.

## Algorithm 2 | cost of a complete construction

Work.construct sorts the input and executes a list implementation of the repaired solver. The abstract work recurrence covers comparisons, list scans, extensions, unions with duplicate removal, the bounded searches and traversal. Work.end_to_end proves both the work bound and the output certificate for the same run. Work.odd, Work.five and Work.three connect it to sparsity. The model assumes unit-cost word operations and a weight comparator. The supplied comparator need only agree with the weight order on the input edges. The recurrence measures algorithmic steps under these conventions. No compiler, instrumentation overhead, machine timings or bit complexity of comparing arbitrary weights is certified.

## Fixed weights in Appendix B.1

[Appendix B.1](https://arxiv.org/pdf/2209.03675v2#page=28) gives an edge-failure argument for updating shortcut weights. The paper cites [6] for the model's motivation. We check the mathematical implication presented in v2. The formal proof makes no assertion about how deployed networks behave.

**Quantifiers.** Definition 4 retains the edge set H and computes its weights again after each fault set F. WeightChoice.arbitrary permits a separate approximating assignment for each F, equivalently to using canonical weights. FixedWeights.Static instead asks for one assignment a on H that works for every allowed F.

**Why full static weights fail.** Suppose x and y have finite input distance initially and some admissible F separates them. Noncontraction forces the entire H-distance between them to be infinite, so every alternative route also has infinite cost. If xy is in H its weight must be infinite. With H and all its weights fixed, the same distance must be finite by stretch at the empty fault set. This contradiction works even if xy is absent. More generally, any two allowed fault states giving infinite and finite input distances for the same pair suffice. An initially disconnected pair alone does not give that contradiction.

**Why one fixed edge is different.** Take the unit path 0–1–2 and add a shortcut 02 to the emulator. Fix only its weight at infinity. On 01 and 12 use the post-fault input distances. The original 0-to-2 distance is two, and deleting 01 disconnects the pair. For every fault set the surviving input edges still realize all finite distances, while no emulator edge contracts. Thus the hybrid assignment gives stretch one. The useless shortcut has weight infinity even before the fault. This example uses the arbitrary-weight formulation, since the canonical pre-fault weight of 02 would be two. It qualifies only a reading that freezes one weight while allowing the others to change.

**Additional exact criterion.** For positive integer t and no limit on size, a single fixed weighted emulator exists exactly when every allowed F and every pair x,y satisfy

    dist(G minus F, x, y) ≤ t · dist(G, x, y).

Necessity compares post-fault noncontraction with pre-fault stretch. For sufficiency retain the original edges with fixed weights t times the input weights. The displayed condition on each endpoint pair prevents contraction. The original routes give the stretch inequality because deleting edges can only increase the target distance. This characterization is a supplement beyond the paper's example. It does not imply sparsity. See [FixedWeights.lean](EpicFail/FixedWeights.lean) for all three results.
