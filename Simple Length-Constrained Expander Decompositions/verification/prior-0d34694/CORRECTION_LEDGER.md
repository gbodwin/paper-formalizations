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

All three original all-real claims have counterexamples. At s = 5/2, singleton insertions of K(a,a) qualify since any earlier detour needs ≥ 3 hops. Each forest has ≤ 2a−1 edges, requiring ≥ a²/(2a−1) forests against O(a^(4/5)). For the cuts give each edge length 9, capacity 1, and each vertex weight 1. Set h = 10 and φ = 1. Raising one edge by hs = 25 leaves direct length 34 and detours ≥ 27. Expansion forces all edge lengths above 10, hence cost > a²/25. Cutting every edge once at value 1 gives T = a², M = 2a², and scaled union cost 5a²/3 with volume 2a. The resulting loss over T/M is 5a/3. See the [diagram and second family](CORRECTION_DECISION.md) for details. The particular singleton calculation is mathematical. Lean refutes both cut rates using a maximal sequence.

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

## Appendix A and the proof of Lemma 4.2

The following are **substantive defects in internal claims**. The package records the literal failures. It uses an alternative proof for Lemma 4.2 and makes no assertion that the printed A.1–A.7 chain is certified. The approved edits concern the three exponents and Definition 2.13. The failed Appendix formulas are reported as such and are not assumptions of the replacement proof.

1. **A.1–A.2.** A.1 asks an undirected matching to realize each ordered matrix on N copies. An asymmetric directed demand is impossible. A.2 presumes the matching exists. For actual near stage witnesses the reverse-order argument works conditional on a valid representation. The replacement uses separate incoming and outgoing representatives and selects one role per copy, keeping at least M/4 distinct edges on exactly N copies. The selected graph is s-parallel-greedy.
2. **A.3–A.4.** Count one canonical direction per matched edge. Every nonroot vertex occurs in an augmented child set, so twice the mass is at least n−1. [Lean](LengthExpander/SourceDetails.lean) accepts arbitrary supplied matching data. Root selection is not implemented.
3. **A.5–A.6.** A.5 divides by 2α, potentially producing 1/2 instead of an integer, and is undefined for α = 0. A.6 claims mass ≥ Σᵢ |Dᵢ|/(4α). Three copies of a reciprocal unit demand on two vertices give the same undirected edge three times. The simple union has α = 1. Scaled mass is 1/2 with one orientation, at most 1 with both, versus the required 6/4. A minimal numerical statement for the fractional expression when defined is mass ≥ |E(G(D))|/(4α), obtained by summing A.4 over the trees. This counts distinct edges and **does not imply** the printed demand bound. The replacement uses an integral demand on the nonisolated vertices of the selected graph, with mass at least |E(H)|/α.
4. **A.7.** The printed statement promises a respecting integral 2h-near demand, strict h(s−1)-separation and mass ≥ M/(4α) from arbitrary separated demands. None of the issues with A.1 or A.5 is resolved there. On three disjoint unit edges at h = 1 and s = 2, cut all at value 1 and use only one reciprocal pair. The maximum volume is 6 but scaled mass is at most 1, short of 6/4. Choosing attaining demands fixes the comparison to M only. Even for attaining demands on a two-edge path the one-orientation formula can give 1/2 instead of 1. Original-graph nearness alone can also fail strict separation on a triangle. See the [additional examples](verification/release/SOURCE_REVIEW.md).
5. **Sufficient replacement.** At each actual prefix choose an attaining near, respecting, separated integral witness. If the N-vertex real s-parallel-greedy graphs have arboricity ≤ α and M > 0, there exists an integral respecting demand near at 2h, strictly separated by the prescribed union at h(s−1), of size ≥ M/(4α). This is the consequence needed by 4.2. It changes the construction and the role of α. It does not claim the original formula succeeds for arbitrary demands. The [checked volume estimate](LengthExpander/GenericUnion.lean) gives M ≤ 4 floor(α) W, where W is attained. Thus W > 0 and scaled cost ≤ 2T gives 8α T/M without dividing by a possibly zero target sparsity. [Full argument](verification/release/GENERIC_PROOF.md).

## Local text and index fixes

Cite Definition 2.11 for sparse sequences. In 3.2 use the union of Mⱼ for j < i. Use Σⱼ<ᵢ Cⱼ in A.7 and in both prefix sums in the final proof. In A.2 a detour has q ≤ s hops, giving distance ≤ qh ≤ sh, enough to contradict strict separation. In the discussion of 2.5 a zero-length edge cut at value one reaches exactly the threshold and remains usable. For singleton insertion the girth is ≥ floor(s)+2. At small output slack, apply the volume bound directly rather than invoking 5.2 outside its printed domain. These details do not alter the main numerical estimates.

Prior algorithms, external flow equivalences and executable runtime bounds are outside this verification. The existence proof uses classical choices and at most n² sparse steps.
