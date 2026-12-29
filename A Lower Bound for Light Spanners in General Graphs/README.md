# A Lower Bound for Light Spanners in General Graphs

Greg Bodwin and Jeremy Flics. Lean formalization of [arXiv:2406.04459v3](https://arxiv.org/pdf/2406.04459v3), 6 September 2024. The sole source is the 13-page arXiv PDF with SHA-256 `b384af65db86ff84ce20dcf820a88ed863e6fa86da618f9f7e9c5b94e5313496`.

## Checked scope

Theorem 4, Corollary 5 and both strengthenings in Corollary 8 are proved. The only conjecture assumed by Theorem 4 and Corollary 5 is GC(k−1), for each fixed integer k ≥ 2. Stretch three and both versions of Corollary 8 are unconditional. No declaration asserts that the girth conjecture is true for general k. The §3 extremal formulation uses a uniform bound for all sufficiently large sizes. All powers are of nonnegative quantities. Positive integer powers clear roots, and the existential constants already absorb the corresponding powers.

* `Rigidity.lean` proves Theorem 6 and the precise implication from the constructed girth threshold to equality of every eligible spanner with the graph.
* `Statements.lean` defines the input, graph minimum spanning tree, constants, scales and families. It proves the cited Theorem 1 for positive weights, GC(1) and the reduction of Theorem 4 to the high-girth family.
* `Exponents.lean` proves Corollary 5 from the uniform lower-bound family and specializes to stretch three under the construction step. The asymptotic statement starts at a size cutoff. No nonzero lightness guarantee for a single vertex is asserted.
* `CycleCount.lean` proves Lemma 10(3) as an explicit bound on unoriented cycles containing one edge. Fixing the direction and starting with the designated edge makes the traversal unique. After the fixed edge, one chooses at most d^(2c−1) extensions and at most n opposite vertices. In v3 p. 6 only 2c choices of an opposite vertex have the designated edge in the opposite 2c-edge path, even though the last paragraph counts 2k+2c. The bound here is per edge.
* `Weighted.lean` proves the strict-girth part of Corollary 8 given the k=2 construction, using the actual Moore bound against all unweighted competitors. The original integer exact-girth conjecture is left open.

* `EndpointCount.lean` bounds the number of endpoint assignments meeting the budget of Lemma 13. The encoding uses the first endpoint, direction, and a set of cumulative step positions. The explicit constant is 8.
* `IncidenceSampling.lean` proves that an injection of the ordered incidences into the global product gives the same uniform probability. It sums over a collection of cycles with an explicit factorial cutoff for Lemma 14. The graph-specific applications are in `EventBounds.lean`.
* `Survival.lean` sums the geometric bounds and double counts deletions to produce a single outcome retaining at least half the designated edges. This does not assume independence between different cycles.

* `Spanning.lean` and `Pruning.lean` build an actual weighted graph on Fin N from a set of chords. They show that every pure cycle uses at least N edges, the MST weight is N−1, the surviving edge count yields a finite lightness bound, and removing all threatened chords gives strict weighted girth. The last construction bullet in v3 uses the letter G where the surrounding proof requires the expanded graph H′.
* `Clusters.lean` and `Embedding.lean` give the cluster positions, separation including the wrap-around edge, and an injective map of unordered input edges to non-cycle chords.
* `Nonintegral.lean` proves the exact nonintegral variant of Corollary 8 with a realized girth of 9/2 on eight vertices. It is independent of the strict-girth variant.

* `Projection.lean`, `Complement.lean` and `CycleProjection.lean` establish Lemma 12, including orientation, preservation of distinct edges in the projected trail, and a lower bound on the connector cost. A minimal circuit is a simple cycle.
* `Incidences.lean` and `EventBounds.lean` supply the actual injection and candidate counts of Lemmas 13–14. They use the direct gaps between the endpoint offsets.
* `FixedProjection.lean` and `Construction.lean` give a finite construction, for fixed k and s = ε⁻¹ > 2k. Every deleted edge is covered by the c = 0 list. A single assignment keeps half of the chords. The theorem takes explicit girth, maximum degree, capacity, and factorial inequalities.

* `Bipartition.lean`, `Core.lean`, `Buckets.lean`, `Split.lean`, `Regularize.lean` and `SourceFamily.lean` prove Lemma 10. A fair coloring keeps at least half the edges. Deleting low-degree nodes before splitting charges every deletion to an original vertex. Splitting each remaining vertex by residue classes of its neighbor indices preserves edges and girth. For r=k−1 and t large, the source order m lies between (Ct²)^r/C and 5(Ct²)^r. Degrees lie in [t²,Ct²].
* `Sizes.lean` and `Parameters.lean` make the fixed-k choice explicit. Write L=2k−1, S=chordFactor k C and K=sizeFactor k C. Given a sufficiently large output order N, choose maximal integer t with Kt^L ≤ N. Then N ≤ K·2^L·t^L. Taking s=St gives ε=1/s. The unused part of the N-cycle extends only the last spacer. This meets the capacity and factorial cutoffs and makes the final lightness inequality uniform in N.
* `Main.lean` proves `girth_construction`, `theorem4`, `corollary5`, `three_spanners`, and `corollary8`. The main definitions are in `Statements.lean`. Theorem 4 uses natural powers to express N ≤ B·ε·ℓ^k, with B positive and constant across orders. The scale uses 1/A ≤ N·ε^(2k−1) ≤ A.

* `FiniteOrders.lean` gives Corollary 5 at every order n ≥ 2, using unit trees for the finite prefix. It also proves the conditional strict comparison for all even g ≥ 4. `StatementCheck.lean` separately derives the main claims using the explicit all-pairs distance definition, arbitrary input MSTs and γ at girth above 2(k−1).
* `Circuit.lean` proves that a projected circuit of length less than twice the source girth is simple. `ChordUniqueness.lean` proves that the ordered heavy-edge list and endpoints determine a short simple lifted path. `LiftedCycles.lean` and `Expected.lean` count actual normalized low-weight cycles through one directed edge and prove Lemma 14 for each c.
* `Arcs.lean` gives direct paths in each cluster and their minimality. `LiftPath.lean` and `Realization.lean` construct the corresponding lifted path and identify exactly the event counted in Lemma 13.
* `Cutoff.lean` proves the factorial estimate, an explicit sufficient constant 1/(64D) when d^(k−1) ≤ D^(k−1) n, the passage to smaller c, and the substitution N = 4ksn. `GeneralCycles.lean` and `GeneralConstruction.lean` prove the general finite construction when s ≥ 3 and the cutoffs hold through c = ⌊k/s⌋. They include the finite form of the scaling calculation in Lemma 11. No unquantified assertion about how fast k may grow with n is used.

## Theorem 9 and the scope of the citations

Theorems 3 and 15 print ε > 0. On a fixed tree with at least two vertices every spanner has lightness 1, so a uniform upper bound proportional to 1/ε cannot hold as ε increases without limit. `Comparison.lean` checks the numerical obstruction. The approved correction restricts only these cited estimates to 0 < ε < 1, following [Le and Solomon, Theorem 1.6](https://arxiv.org/pdf/2008.10582#page=8). Lean uses real division with 0/0 = 0 at n = 1. The asymptotic results avoid any need for this convention.

`Technical.lean` states the external extremal upper estimate as the explicit hypothesis `Cited15`. The proof of that literature result is outside this project. Theorem 3 follows from it and the checked Moore bound with constant 2B. Under the same citation, `theorem9` proves the implication in §3 from either proposed improvement, retaining GC(k−1) in each branch. The first branch takes ε = 1/2. In the second, the original scale forces ε < 1 eventually. Both compare the same spanner on the same graph. The induction with the paper's base is available as `theorem9_with_base`, and `theorem9` derives that base by the k = 2 step and GC(1). Neither hypothetical improvement is asserted.

## Reading the finite statements

The [v3 crosswalk](CROSSWALK.md) links the definitions, conjectures, results and intermediate estimates to their source lines. The additional checks in `Fidelity.lean` use the existing proofs as lemmas.

* The extremal form of the girth conjecture gives a connected witness at positive orders. This yields both unweighted comparisons. The spanner and strict weighted-girth problems have identical sets of lightness upper bounds, without requiring that a maximum be attained.
* For any positive proposed constant in an ε-independent bound, `epsilon_necessary` gives counterexamples at every sufficiently large order, conditional on GC(k−1). Take k = 2 for the unconditional case. The qualitative extension `slowly_growing` lets k tend to infinity with 2^k ≤ n and kε < 1 under the family of conjectures. Its constants may depend on k. The separate finite theorem `variable_parameters` retains the explicit dependence on density, degree and k.
* Lemma 10 can use the same constant for every c ≥ 1. A further application of the paper’s vertex split caps the degree at 2t² and the degree sum gives (2t²)^r ≤ m. The bound on the r-th power of the cycle count is then m^(r+2c−1). The original, less specialized family suffices in the fixed-k construction.
* The general calculation takes s = 1/ε integral, as allowed in §2. The inequality in `variable_parameters` uses c = ⌊k/s⌋ and N = 4ksn. The exact substitution keeps the factor 4^(k+2c) and controls the factorial via the explicit constant 64. Lemma 11 uses 4k ≤ 8^(k−1) to retain a single factor k after taking roots. Constants hidden in Θ estimates need not remain unchanged when raised to powers depending on k.
* The all-positive-order family in `corollary5_positive_orders` makes the singleton convention explicit. The uniform Ω estimate holds for every n ≥ 2. At n = 1 both weights vanish. A positive lower bound on the singleton ratio would be impossible under totalized division.

## Reproduction

Use the repository root with the pinned Lean 4.34.0 and mathlib revision 5ed2965256430c3649e86755f9576b54eca72435 in `lake-manifest.json`. After preparing the pinned dependency packages, run

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Hamiltonian Mathlib.Combinatorics.SimpleGraph.CycleGraph Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Nat.Choose.Bounds Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Powerset Mathlib.Order.WellFounded Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Walk.Counting Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Push Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Basic.ENNReal.Inv Mathlib.Basic.ENNReal.Real Mathlib.Data.Finset.Powerset Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
bash "A Lower Bound for Light Spanners in General Graphs/check.sh"
```

The script checks the pinned dependency heads and tracked files, builds the needed LightSpanners and VFTSpanners modules from this repository in a fresh directory, then checks all of this paper’s modules with warnings as errors and autoImplicit disabled. The audit uses Lean.collectAxioms including private and generated declarations. The only permitted foundational axioms are propext, Classical.choice and Quot.sound. The kernel replays the project modules against their imports. Inspection of the statements remains a separate check.

The shared graph libraries supply only formal definitions and already checked mathematical results. They do not replace any part of the arXiv source.
