# Approved Appendix corrections and exact counterexamples

## Approved representation in A.1–A.2

Use the disjoint outgoing and incoming representatives of each copy for every ordered input. The [formal statements](../../LengthExpander/ApprovedMatching.lean) count the stage edges separately for each ordered pair and retain the real s-parallel-greedy condition for both the full graph and every induced selection of one role per copy. The full graph has 2N vertices. Each selection has N. See the [ledger](../../CORRECTION_LEDGER.md) for the triangle examples and the proof using actual prefixes.

The original single-pool matching is also analyzed below to make the failures of the printed claims precise. Its graph and the new graph can have different arboricities. All statements about the original matching are conditional on its existence.

## Replacement Definition A.5

> Keep the given copy matchings. For each positive integer j, form the simple graph of copy edges occurring in at least j matchings. On the original vertices, take a maximum-size integral A-respecting demand supported on projections of distinct copies at graph distance one or two in this graph. Sum these demands over the nonempty graphs. The empty sum is zero.

The two possible distances are exactly the parent–child and sibling configurations used in A.3. This replaces the scaled average in A.5. It keeps the matching family, its simple union, its arboricity and the coefficient in A.6 wherever the printed A.1 representation exists. The sum in A.6 need not respect A on arbitrary repeated inputs. A.6 only asserts mass. In the cut application at most one layer contains an edge, so the result respects A. The checked results include both the literal representation whenever supplied and the approved two-role representation for arbitrary ordered inputs. The latter changes A.1, as detailed in the [ledger](../../CORRECTION_LEDGER.md).

## A.6 · original statement and obstruction

[Definitions A.1 and A.3](https://arxiv.org/pdf/2510.10227v1#page=14) · [Definition A.5 and Lemma A.6, printed page 15](https://arxiv.org/pdf/2510.10227v1#page=16)

In the following faithful mathematical restatement, D = (D₁,…,Dₖ) consists of integral ordered A-respecting demands. Eᵢ is a supplied A.1 matching on A(v) copies of each v, H is the simple union of the Eᵢ, and α is its arboricity. Root each tree T in a minimum forest cover. A.3 pairs children, adding the parent if the number of children is odd, and counts each pair once in a canonical direction. Let P be the sum of these tree demands projected to original vertices. **A.5 defines Δ = P/(2α). A.6 asserts for any such G, A and D that**

    |Δ| ≥ (Σᵢ |Dᵢ|)/(4α).

The quotient requires α > 0. The checked form Σᵢ |Dᵢ| ≤ 4α|Δ| includes the empty case without division.

**Two vertices suffice.** Use one unit-capacity edge with A(u) = A(v) = 1. Repeat the reciprocal demand Dᵢ(u,v) = Dᵢ(v,u) = 1 three times, all other entries zero. Each literal undirected matching is the same edge.

    E₁    u ─ v         ordered mass 2
    E₂    u ─ v         ordered mass 2
    E₃    u ─ v         ordered mass 2
    H     u ─ v         one distinct edge, α = 1

A.5 gives mass 1/2, or at most 1 if both directions are counted. A.6 requires 6/4 = 3/2. Each half-unit also conflicts with the integral demand definition. The approved rule gives three layers, each admitting both directions, for total mass 6.

**Why a lighter change to the printed inequality falls short.** Summing the unaltered A.4 over a forest partition only gives |P| ≥ |E(H)|/2. Thus the old fractional expression has mass ≥ |E(H)|/(4α). This substitutes distinct edges for all ordered demand units. The ratio can be arbitrarily bad under repetitions. Canonical orientation also matters without repetitions. On a unit path x–y–z with A = 1, h = 1 and s = 2, cut xy and then yz at value 1. Each stage attains two reciprocal units. Root H at y and pair x and z. The scaled canonical mass is 1/2, below 4/4. The new rule preserves the printed bound instead of adopting the weaker distinct-edge estimate.

## Why the same constant survives

Write Hⱼ for the jth frequency graph. Each occurrence appears in one unit of the count Σⱼ |E(Hⱼ)| = Σᵢ |Eᵢ|. Each Hⱼ is covered by α forests by restriction. For the literal one-pool representation, |Dᵢ| ≤ 2|Eᵢ| because an undirected edge contributes to at most two ordered entries.

A short proof using the original tree idea is available on this literal domain. In Hⱼ take a largest forest from the restricted cover, with at least |E(Hⱼ)|/α edges. Root its trees and use A.3. Orient each pair so no copy has two arrivals or two departures. Process parents before children. A vertex appears once as a child and at most once as an added parent. In the latter case orient its second pair in the opposite role. A.4 gives at least half the forest edge count in integral units. Projection respects both budgets. The maximum in the approved definition does at least as well. Summing yields the asserted 1/(4α) bound. This short orientation proof is mathematical. The checked proof below also handles asymmetric ordered demands.

**Exact Lean proof.** The printed A.1 matching need not exist for asymmetric demands. The approved A.6 theorem covers every supplied literal realization, including reciprocal and repeated inputs. A second theorem covers every ordered input via the previously verified outgoing and incoming copy allocation. This extension uses a different graph and does not identify its arboricity with the original one.

Let d = 1 for the literal representation or 2 for the directed one. At most dA(v) copies project to v, and d|Dᵢ| ≤ 2|Eᵢ|. In each Hⱼ, let S be the nonisolated copies. Forest counting gives |E(Hⱼ)| ≤ α|S|. The verified Hall argument assigns each member of S a distinct target one or two edges away. Projection gives mass |S| with budgets dA. The verified integral extraction gives a supported A-respecting demand of mass at least |S|/(2d). Maximality gives the same bound for the chosen layer. Summing and cancelling d yields Σᵢ|Dᵢ| ≤ 4α|Δ|. See `literal_A6`, `directed_A6` and `repaired_A6` in [AppendixProposal.lean](../../LengthExpander/AppendixProposal.lean).

## A.7 · actual and attaining witnesses

[Lemma A.7, printed pages 15–16](https://arxiv.org/pdf/2510.10227v1#page=16) · [Use in Lemma 4.2, printed pages 17–18](https://arxiv.org/pdf/2510.10227v1#page=18)

**Original statement.** Given G, A, cuts Cᵢ and A-respecting h-length demands Dᵢ such that Cᵢ hs-separates Dᵢ in the preceding graph, let α be the arboricity of G(D). A.7 asserts that the A.5 demand is

1. A-respecting and 2h-length in G,
2. strictly h(s−1)-separated by C* = (1+1/(s−1))Σᵢ Cᵢ,
3. of size at least (Σᵢ A₍ₕ,ₛ₎(Cᵢ))/(4α).

The text actually writes Σₗ<ᵢ Cᵢ in the prefix. Read Σₗ<ᵢ Cₗ as in Definition 2.11. The same index typo occurs twice in the final proof. Dᵢ is not required to attain the maximum Mᵢ = A₍ₕ,ₛ₎(Cᵢ), evaluated at lengths ℓ + hs Σₗ<ᵢ Cₗ. The proof asserts |Dᵢ| = Mᵢ without this hypothesis.

**Small single-stage failure with no prefix ambiguity.** Take three disjoint unit edges, all capacities and node budgets one, h = 1, s = 2. Increase each edge by cut value 1, costing 3. Each length becomes 3. The maximum is six ordered units. A reciprocal demand only on the first edge is a valid separated input. H has one edge and α = 1. A.5 returns at most one unit, below 6/4. With five edges instead, even the new A.5 has mass only 2 against 10/4. In fact no fixed demand-only rule can cover both the cut of the first edge alone and the cut of all five. For the first cut only the first pair is 2h-near and strictly separated at h(s−1) = 1, so the output can have mass at most 2.

**Even cut-dependent output cannot rescue the universal bound.** Use K(5,5) with unit lengths, capacities and budgets, h = 1, s = 2. At stage i = 0,…,4 cut all five edges xⱼ–y₍ⱼ₊ᵢ mod 5₎ at value 1. Each stage costs 5. Every matching edge has length 1 at its own prefix, then length 3. Any alternative route needs at least three unit edges. Thus each stage attains mass 10 by reciprocal matching demand. Instead supply just the reciprocal pair x₀–yᵢ each time.

    Supplied matching union           Five full matchings
                 y₀                   total cost       25
                  │                   total volume     50
          y₁ ─── x₀ ─── y₂           arboricity H      1
                ╱  ╲                  required mass   12.5
              y₃    y₄                entire budget    10

The other four left vertices are isolated in H. This is a star, so α = 1. Every A-respecting demand has mass at most 10. The contradiction uses correct prefixes and even satisfies stagewise nearness. Changing only the proof or the output rule cannot repair A.7.

**Stagewise nearness also matters.** Take the unit triangle x,y,z. Both cuts assign 1 to xy and yz, leaving xz alone. Supply reciprocal xy then reciprocal yz. The second demand is near only in the original graph. Root H at y and pair x with z. Their final distance is exactly 1 = h(s−1), violating strict separation. This issue is independent of the volume comparison.

**Approved A.7 correction.** Keep (1) and (2) and require nearness at the actual prefix. For arbitrary stagewise witnesses use the lower bound Σᵢ|Dᵢ|/(4α). For witnesses attaining each stage maximum, state the original ΣᵢMᵢ/(4α) conclusion unchanged. That additional hypothesis is a genuine restriction in the standalone lemma. The proof of 4.2 already chooses such witnesses.

The repaired stagewise geometry prevents any copy edge from recurring. A pair strictly farther than hs after one stage can never be h-near at a later prefix. Thus only the first layer can be nonempty. For an adjacent copy pair the original distance is ≤ h and the final distance is > hs. For a two-edge pair, the two incident edges have different stages. Immediately after the earlier cut, one edge projects to distance > hs and the later edge to distance ≤ h. The exterior distance is therefore strictly > h(s−1), and can only increase. The original exterior distance is ≤ 2h. Applying C* at h(s−1) gives exactly the same lengths as applying the original sum at hs.

## Downstream impact and verification status

* `repaired_A7` proves the actual-witness version. `attaining_A7` and `literal_A7` prove the maximum-volume conclusion for attaining witnesses. `directed_A7` proves both the directed-graph estimate and the original N-vertex cap estimate for the same output. `all_cuts` supplies attaining witnesses and directed allocations for every finite list of nonnegative cuts.
* For the N = |A| bound, retain one incoming or outgoing representative of every copy. The induced graphs are s-parallel greedy on N vertices. Averaging retains a quarter of the units. Hall's construction there respects A directly, and its pairs are eligible for the chosen maximum on the larger graph. Thus M ≤ 4α(N,s)|Δ|. Since C* costs at most twice the total input cost T, the original Lemma 4.2 loss **8α(N,s)T/M** survives. No arboricity hypothesis at 2N is substituted. The approved main results, rounded exponents and zero exception are unaffected.
* These statements concern finite sequences. A quotient uses α > 0. Lean uses the cross-multiplied form including zero. The counterexamples are mathematical and checked by [exact Python examples](check_appendix_examples.py), separately from the Lean proofs of the approved replacements.

## Integration record

The [integrated module](../../LengthExpander/AppendixProposal.lean) preserves every definition and proof in the independently checked proposal. Only the root import and introductory comment changed. The original file had SHA-256 c51ff7b26b0628eae069a932ae75f7556b9d8ab045ad270b0ba40a2d44e0d24e. From line 4 to the end the common SHA-256 is bd317f5cb85c5d95011550da7e0bc5513164143a2a7090d1f9fbc0200d7b01dc. Lean numbers layers from zero, testing frequency > j, with a final empty layer. This gives exactly the positive layers above because empty layers support only zero.

[AppendixBridge.lean](../../LengthExpander/AppendixBridge.lean) proves the reverse-order property for any supplied stage matchings, constructs perfect pairings for augmented child sets, and deduces the precise inequality M ≤ 4KW from the layered demand. This is the same input used for the arithmetic in [Lemma 4.2](../../LengthExpander/GenericUnion.lean). That original Lean theorem still calls its earlier independent volume proof. The 58 modules from the preceding checkpoint are unchanged. The new ApprovedMatching module makes the two approved statements explicit.
