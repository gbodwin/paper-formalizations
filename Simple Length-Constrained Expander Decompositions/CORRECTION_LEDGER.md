# Correction ledger for the private companion

[Simple Length-Constrained Expander Decompositions, arXiv 2510.10227v1](https://arxiv.org/html/2510.10227v1) · [Statement inventory](verification/release/INVENTORY.md) · [Detailed examples](verification/release/SOURCE_REVIEW.md)

## Approved correction to Definition 2.13

**Approved for decomposition outputs only.** Keep the nonzero requirement in [Definition 2.5](https://arxiv.org/pdf/2510.10227v1#page=7). Add one sentence to [Definition 2.13](https://arxiv.org/pdf/2510.10227v1#page=8).

> For a decomposition only, permit the identically zero function if the graph has no edges, or if |A| = 0 and every edge has positive capacity.

For Theorem 1.2 use the cost inequality directly when m = 0. For Theorem 5.1 use |C| ≤ κφ|A|, including at |A| = 0. Keep every graph and all parameters. This is a genuine exception to a definition, even though its application is confined to impossible inputs. No such exception is needed for the union outputs.

**Necessity.** On an edgeless graph there is only one function on E. On a single edge of capacity one take A = 0, h = 1, s = 2 and φ = 1. Every nonzero cut has positive cost but the allowed cost is zero. Both graphs already expand because every respecting demand has mass zero under the paper's degree constraint. In general a positive value on an edge of positive capacity contributes strictly positive cost.

**Sufficiency everywhere else.** Write N = |A|, r = floor((s+1)/2), t = 2r and κ₀ = 8t(2N)^(1/r). For any δ > 0 and N > 0 pick an edge e and start with a singleton D(e) = δφN/(1+Uₑ). For N = 0 pick a free edge and set D(e) = 1. Apply the verified decomposition at lengths ℓ + hsD and return D+C. Its final lengths are exactly those of the second solution. The cost is at most (κ₀+δ)φN. With δ = 1 this retains the same asymptotics for N ≥ 1. At N = 0 the cost is zero, so κ = 0 also works. At unit capacities and original degree weights N = 2m ≤ n², yielding the simplified claim for every m > 0. The proof does not require expansion to be monotone.

[NonzeroOutput.lean](LengthExpander/NonzeroOutput.lean) proves necessity for every budget multiple and sufficiency at κ₀+δ for every δ > 0. The auxiliary estimate with coefficient 8 allows an unrestricted zero output. The [final theorem](LengthExpander/ApprovedDecomposition.lean) imposes the approved restriction and supplies the following bounds.

* `ApprovedDecomposition` combines the unchanged cost and expansion predicate with a nonzero increase on E or one of the two stated exceptions. `approved_zero_iff` proves that every approved solution vanishes on all actual edges **if and only if** one of those exceptions holds. Values off E are irrelevant.
* `approved_decomposition` proves 5.1 with κ = b t (2N)^(1/r) for **every fixed b > 8**. For N > 0 take δ = (b−8)t(2N)^(1/r). For N = 0 both sides of the cost bound are zero, even when a free edge requires a nonzero increase. This preserves the big-O estimate. The endpoint b = 8 is not claimed under the stricter definition.
* `approved_degree_decomposition` proves 1.2 with cost ≤ 36t n^(4/t) φm, using b = 9, N = 2m ≤ n² and 2^(2/t) ≤ 2. If m > 0 the result is nonzero. Since t ≤ 3s/2 and 2/t ≤ 3/s, this is at most 54s n^(6/s) φm for n ≥ 1. For integer s ≥ 2 we have t ≥ s, giving at most 54s n^(4/s) φm. These imply the previously recorded 256 and 64 bounds, respectively. For n = 0 the cost is zero directly.

## Approved changes in the three theorems

Here T = Σᵢ |Cᵢ|, Mᵢ is the maximum size of an A-respecting integral ordered demand that is h-near at its own prefix ℓ + hs Σⱼ<ᵢ Cⱼ and strictly hs-separated by Cᵢ, and M = Σᵢ Mᵢ. Keep h ≥ 1, real s ≥ 2 and φ > 0 in the cut theorems. Preserve both row and column bounds, the original graph weights, strict separation and all occurrences of the actual metric scale hs.

| Source | Original claim | Approved claim and certificate |
|---|---|---|
| [1.3 and its restatement in §3](https://arxiv.org/pdf/2510.10227v1#page=4) | Arboricity O(s n^(2/s)) | O(s n^(1/r)) for every real s ≥ 2. [Actual partition](LengthExpander/RadiusPartition.lean) into at most ceil(8r n^(1/r)) forests. |
| [4.1](https://arxiv.org/pdf/2510.10227v1#page=12) | Sparsity O(s N^(2/s) T/M) | O(s N^(1/r) T/M). [Explicit bound](LengthExpander/RoundedCutBounds.lean) 512t N^(1/r) T/M. |
| [5.1](https://arxiv.org/pdf/2510.10227v1#page=12) | Slack O(s N^(2/s)) | O(s N^(1/r)). The [final proof](LengthExpander/ApprovedDecomposition.lean) uses the exact approved zero exception above. |

Keep the union (1+1/(s−1)) Σᵢ Cᵢ, h′ = 2h, s′ = (s−1)/2. For even integers the exponent is 2/s, and for odd integers it is 2/(s+1). Since 1/r ≤ 3/s, 1.2 and 1.4 keep s n^O(1/s). Update the corresponding exponents throughout the proofs, including §3.3 and §5. Lemma 4.2 keeps **8α(N,s) T/M**.

All three original all-real claims have counterexamples. At s = 5/2, singleton insertions of K(a,a) qualify since any earlier detour needs ≥ 3 hops. Each forest has ≤ 2a−1 edges, requiring ≥ a²/(2a−1) forests against O(a^(4/5)). For the cuts give each edge length 9, capacity 1, and each vertex weight 1. Set h = 10 and φ = 1. Raising one edge by hs = 25 leaves direct length 34 and detours ≥ 27. Expansion forces all edge lengths above 10, hence cost > a²/25. Cutting every edge once at value 1 gives T = a², M = 2a², and scaled union cost 5a²/3 with volume 2a. The resulting loss over T/M is 5a/3. See the [diagram and second family](verification/sharp/ARGUMENT.md) for details. The particular singleton calculation is mathematical. Lean refutes both cut rates using a maximal sequence.

## Domains and included cases

* **Definitions 2.9–2.11.** A quotient with volume zero is undefined. Require positive volume for finite sparsity. A nonempty sparse sequence is automatically finite, since every step permanently removes a near ordered pair. For 1.4 say nonempty. For arbitrary cuts in 4.1 and 4.2 require M > 0, with no per-step positivity or sparsity condition. The Lean theorems concern finite lists. A divergent sum is not a finite real edge function.
* **Convergent infinite sums.** There is also a mathematical extension when an arbitrary countable list has a finite sum on each edge. Only finitely many stages have positive volume, since every such stage removes a near pair permanently. Stop at the last such stage. Its prefix has the same M. Its output volume W cannot decrease when further cuts are added, since output nearness uses the original lengths and separation uses the increased lengths. Apply the prefix volume inequalities M ≤ 4 floor(α) W or the corresponding rounded estimate, then bound the final cost by 2T. This extension is outside the finite Lean statement.
* **Small output slack.** §2.2 assumes s ≥ 2. Apply Definitions 2.9 and 2.10 also at the printed s′ in 1.4, 4.1 and 4.2, including 2 ≤ s < 5. Here h′s′ = h(s−1) ≥ 1. The new proof `union_nonzero_on_edges` verifies strict positivity on an actual edge from the input M > 0. This matters when s′ < 1, where output volume alone would not guarantee a nonzero function.
* **Theorem 2.1.** State the cited density criterion for nonempty subsets and nonnegative integer forest counts. The empty subset gives 0 ≤ −α for positive α. A triangle passes the nonempty test at α = 3/2 but needs two forests. The cited theorem is bypassed by direct forest construction.
* **Lemma 3.4.** Say n ≥ 1. At n = m = 0 the premise holds and a positive-length path is impossible. The empty graph has arboricity zero directly. This is a boundary defect in the lemma, without impact on 1.3.

## Proof corrections preserving the conclusions

| Location | Printed step | Repair |
|---|---|---|
| Introduction, §5 before 5.2 | Every decomposition costs ≥ φm. Sparse cuts cost ≤ φm at degree weights. | Delete the asserted universal lower bound. Use φm as normalization. The sparse upper bound is φN = 2φm at unit capacities. The [single-edge examples](verification/release/SOURCE_REVIEW.md) disprove both original inequalities. |
| §3 | Even/odd proof applied with real s. The full hiker trajectory is called a path. | Floor the unit-hop threshold and take radius r with 2r ≤ floor(s)+1. The trajectory is an increasing walk. Its required short prefix is simple. Handle low density separately and sample nr edges only if available. |
| After 4.1 and proof of 5.1 | Σᵢ (Tᵢ/Mᵢ) ≤ φ | Sum Tᵢ ≤ φMᵢ and divide once to get T/M ≤ φ. Two disjoint unit edges at h = 1, s = 2 and φ = 1/2 give two ratios of 1/2 and a combined ratio of 1/2. Both printed inferences fail. |
| 5.2, equation (5.1) and conclusion | Sparsity = φ and cost = φ times volume | Use ≤ in both places. Positive volume and the row bound imply cost ≤ φN. |
| Proof of 5.1 | Maximality guarantees expansion after the scaled union | Return the unscaled sum, which has the maximality guarantee. Use the scaled version only for an upper bound, or bound sequence cost directly. The empty sequence needs no ratio. See the [counterexample to rescaling](verification/release/SOURCE_REVIEW.md). |

## Approved Appendix corrections

[Original statements, diagrams, counterexamples and proofs](verification/release/APPENDIX.md) · [Layer construction](LengthExpander/AppendixProposal.lean) · [Connections to A.2, A.3 and 4.2](LengthExpander/AppendixBridge.lean)

* **Definition A.5.** Replace the scaled sum over rooted forests by the following integral demand Δ. For j ≥ 1 let Hⱼ contain each copy edge occurring in at least j stage matchings. In each nonempty Hⱼ take a maximum-size A-respecting integral demand on projections of distinct copies at distance one or two. Sum the demands. The empty sum is zero. Arbitrary repeated inputs can make the sum exceed A. In A.7 at most one layer is nonempty.
* **Lemma A.6.** Keep Σᵢ|Dᵢ| ≤ 4α|Δ|, where α bounds the arboricity of the simple union. This includes α = 0 and gives exactly the original 1/(4α) for α > 0. Repeating a reciprocal unit demand three times on one edge, the original A.5 gives 1/2 instead of the required 3/2. Under the same single-pool matching data the replacement gives 6. Each occurrence contributes once to the total layer edge count. The integral proof covers supplied A.1 matchings and, separately, the full ordered representation with its own forest bound.
* **Lemma A.7.** At each actual prefix require an A-respecting h-near demand Dᵢ strictly hs-separated by Cᵢ. Then Δ respects A, is 2h-near in G, and is strictly h(s−1)-separated by the prescribed union. Its mass satisfies Σᵢ|Dᵢ| ≤ 4α|Δ|. For witnesses attaining the prefix maxima, the original M ≤ 4α|Δ| follows. The distinction is necessary even with correct prefixes. Five cyclic matching cuts of unit K(5,5) at h = 1, s = 2 give M = 50. Supplying one reciprocal star edge per stage gives α = 1 and the original conclusion would require mass 12.5 on total budget 10.
* **Lemma 4.2.** Attaining witnesses exist at every stage. With K the forest count allowed on N vertices, the same Δ satisfies M ≤ 4K|Δ|. Its mass is bounded above by the output volume W. The scaled cost is ≤ 2T, giving exactly 8α(N,s) T/M for M > 0. The [alternative volume proof](verification/release/GENERIC_PROOF.md) is retained. Neither route needs an arboricity hypothesis on 2N vertices.

## Approved Definition A.1 and Lemma A.2

[Definition A.1 and Lemma A.2, printed pages 13–14](https://arxiv.org/pdf/2510.10227v1#page=14) ask for one undirected matching on N = Σᵥ A(v) copies at each stage, counting exactly Dᵢ(u,v) edges between the two fibers for **every ordered pair**. The union is claimed to be N-vertex s-parallel greedy. [Lean](LengthExpander/SourceCorrections.lean) refutes universal existence. On a unit edge with unit budgets, D(u,v) = 1 and D(v,u) = 0 respects both bounds. An undirected edge gives identical counts in the two directions. For witnesses evaluated at their actual prefixes, A.2 holds for every supplied literal realization by `union_A2` and `literal_trace`.

Even a choice of attaining witnesses cannot always avoid this defect. On the unit triangle with all budgets and capacities one, h = 1, s = 2, apply value one on all three edges, at cost 3. Every nonloop length becomes 3. A directed cycle attains mass 3. Every maximizer has row and column sums one and no diagonal, hence is a directed three-cycle. A matching on three copies contains at most one edge and accounts for at most two ordered units.

    Attaining units           All units as a matching
         x                    x-out ─ y-in
       ↗   ↘                  y-out ─ z-in
      z  ←  y                 z-out ─ x-in

**Definition A.1.** For each v use A(v) outgoing and A(v) incoming representatives. Index both pools by the same underlying copies. For each i assign every unit of Dᵢ(u,v) an unused outgoing representative of u and an unused incoming representative of v within that stage. Join them by an undirected edge. Let H be the simple union of the stage matchings. The [exact count in Lean](LengthExpander/ApprovedMatching.lean) is Dᵢ(u,v) for every ordered pair, including diagonal entries. The construction uses [separate row and column injections](LengthExpander/DirectedDemandMatching.lean). It applies to every A-respecting integral demand.

**Lemma A.2.** Evaluate each witness Dᵢ just before Cᵢ at ℓ + hs Σⱼ<ᵢ Cⱼ. Require nearness at h there and strict separation above hs immediately after Cᵢ. In reverse stage order the full graph H on 2N representatives is s-parallel greedy. For every choice of one role per underlying copy, fixed across all stages, the induced graph on N vertices is also s-parallel greedy with the same labels. See [approved_A2](LengthExpander/ApprovedMatching.lean). A competing earlier walk of q ≤ s hops would yield a walk of length at most qh ≤ hs at the stage of separation. This contradicts strict separation. Restricting to a selection preserves both the matching and walk conditions.

**Use in A.5–A.7 and 4.2.** Use H for the layers and its own arboricity for the graph-specific bound. The separate N-vertex hypothesis in 4.2 is enough for the same dispersed demand. The supplied single-pool versions remain valid wherever such matchings exist. The change is confined to the representation and the graph orders in the auxiliary lemma.

[Directed allocation](LengthExpander/DirectedDemandMatching.lean) uses the separate row and column budgets. A matching edge projects to a positive entry in one orientation. Distances are symmetric. [Role averaging](LengthExpander/RoleSelection.lean) retains one quarter of the stage units on average, since strictly separated demands have distinct original endpoints. Hall's argument on any selected graph gives a respecting demand of mass equal to its nonisolated vertex count and eligible for the full first layer. Thus the same Δ gives M ≤ 4K|Δ| for every N-vertex cap K. The proof does not equate the arboricities of the two graphs.

**Why the prefix matters in A.2.** In the same unit triangle make three cuts, each valued 1 on a different edge and 1/4 on the other two. Evaluated separately at the original lengths, each costs 3/2, raises its target to 3 and the other edges to 3/2, and has the reciprocal pair on its target as its unique maximizing witness. The three literal matchings form a triangle. They cannot be 2-parallel greedy because the last edge closes a two-hop path. Evaluating witnesses after earlier cuts excludes this example. Already after the first cut no distinct pair is 1-near.

**A.3–A.4** are unchanged. Choose any root in the nonempty tree. The unique path to the root gives each nonroot vertex a parent. Given these child sets, `existence_A3` constructs the augmented matchings. For every such matching, orient each pair once. Counting endpoints gives 2|D| ≥ n−1 by [lemma_A4](LengthExpander/SourceDetails.lean). Root selection and the usual parent relation are mathematical input data.

## Local text and index fixes

Cite Definition 2.11 for sparse sequences. In 3.2 use the union of Mⱼ for j < i. Use Σⱼ<ᵢ Cⱼ in A.7 and in both prefix sums in the final proof. In A.2 a detour has q ≤ s hops, giving distance ≤ qh ≤ sh, enough to contradict strict separation. In the discussion of 2.5 a zero-length edge cut at value one reaches exactly the threshold and remains usable. For singleton insertion the girth is ≥ floor(s)+2. At small output slack, apply the volume bound directly rather than invoking 5.2 outside its printed domain. These details do not alter the main numerical estimates.

Prior algorithms, external flow equivalences and executable runtime bounds are outside this verification. The existence proof uses classical choices and at most n² sparse steps.
