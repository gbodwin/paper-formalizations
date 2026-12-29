# Simple Length-Constrained Expander Decompositions

Private proof package for Greg Bodwin, Bernhard Haeupler, D Ellis Hershkowitz and Zihan Tan, [arXiv 2510.10227v1](https://arxiv.org/abs/2510.10227v1).

**Verified under the approved exponent change and the explicit conventions below.** Theorems 4.1 and 5.1 hold for every real s ≥ 2 with exponent 1/r, where r = floor((s+1)/2). Lemma 4.2 has a new proof with the original 8α constant. The integer strengths and the simplified s n^O(1/s) bounds in 1.2 and 1.4 are preserved. The unrestricted real reading of 1.3 is false and a separate author decision remains open. Several literal Appendix claims also fail. This package distinguishes proofs of the main results from checks of the printed claims.

## Exact guarantees

Use the paper's finite simple undirected graph, nonnegative edge lengths ℓ, polynomially bounded integral capacities U, nonnegative integral node weights A bounded by capacity-weighted degrees, h ≥ 1, s ≥ 2 and φ > 0. Put N = Σᵥ A(v) and t = 2r. The cost of a nonnegative cut C is Σₑ Uₑ C(e). Application at scale b adds bC to the lengths. A demand is integral and ordered, with incoming and outgoing totals separately bounded by A.

* **4.1.** Given finite cuts C₁,…,Cₖ, let T be their total cost. At stage i the starting lengths are ℓ + hs Σⱼ<ᵢ Cⱼ. Let Mᵢ be the maximum demand size on pairs at distance ≤ h there and > hs after applying Cᵢ at scale hs. Suppose M = Σᵢ Mᵢ > 0. The cut (s/(s−1)) Σᵢ Cᵢ is sparse at h′ = 2h, s′ = (s−1)/2 with sparsity at most **512t N^(1/r) T/M**. No individual sparsity assumption is needed. The parameter φ is unused.
* **4.2.** If every N-vertex s-parallel-greedy graph has arboricity at most α, the same prescribed cut has sparsity at most **8α T/M**. The [new proof](verification/release/GENERIC_PROOF.md) only requires the arboricity hypothesis at N.
* **5.1.** There is a cut C of cost ≤ κφN with **κ = 8t (2N)^(1/r)** such that at lengths ℓ + hsC there is no (h,s)-length φ-sparse cut respecting A. The proof returns the unscaled sum of a finite maximal sequence.

[Lean for 4.1 and 5.1](LengthExpander/RoundedCutBounds.lean) · [Lean for 4.2](LengthExpander/GenericUnion.lean) · [Original statements, diagram and counterexamples](CORRECTION_DECISION.md)

Since t ≤ s+1 and 1/r ≤ 3/s, both losses have the stated asymptotic form. Even integers keep 2/s and odd integers get 2/(s+1). For unit capacities and degree budgets N = 2m ≤ n². The proofs use the original real scale hs throughout.

**Conventions.** Sparsity has a positive volume denominator. The output formula in 4.1 is evaluated even if s′ < 2. The decomposition predicate allows the zero cut, needed for example on an edgeless graph. The paper's Definition 2.5 literally excludes it. These are disclosed formalization conventions from earlier work. Only the 4.1 and 5.1 exponent edits have been approved here.

## Separate decision on 1.3

Definition 1.1 has no explicit integer restriction. With s = 5/2 singleton insertions of K(a,a) qualify. Earlier alternate walks have length at least three, but at least a²/(2a−1) forests are required. This rules out O(s n^(2/s)).

The recommended separate edit for the author is **for every real s ≥ 2, any n-node s-parallel-greedy graph has arboricity O(s n^(1/floor((s+1)/2)))**. The [checked result](LengthExpander/RadiusPartition.lean) partitions the edges into at most ceil(8r n^(1/r)) forests. Alternatively the printed exponent holds with s explicitly an integer ≥ 2. Neither edit is applied as an approved statement.

## Evidence and limits

* [Inventory of all 34 numbered entries](verification/release/INVENTORY.md) and [JSON index](verification/release/inventory.json) distinguish literal, conditional, corrected and false claims.
* [Source review](verification/release/SOURCE_REVIEW.md) covers the two sum-of-ratios mistakes, odd sampling, maximality, Appendix examples, normalization and runtime scope. The valid step in both proofs is to sum Tᵢ ≤ φMᵢ before dividing by M. Existence is classical. No efficient algorithm is certified.
* [Independent review](verification/release/REVIEW.md), [recursive audit and individual replays](verification/release/replay.log), [fresh replay](verification/release/fresh.log) and [source manifest](verification/release/sources.sha256) refer to proof commit `c42855bb65534373fc99e7ad3b9dab909d7eae2a`, based on `bc02c1cc2fc599fbba0c209da9df34787e430cc3`. All 49 prior proof modules are retained byte for byte.
* The other top-level Markdown files, [SOURCE.json](SOURCE.json) and evidence outside `verification/release` record earlier checkpoints. Their statuses, hashes, scripts and reviews apply to their respective versions. The inherited PDF and HTML digests were not freshly computed.

## Reproduce

From the repository or extracted package root, use Lean 4.34.0 with the supplied Lake manifest and mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. If dependencies are absent, obtain them with `lake exe cache get`. Use the named target in this package because the original Lake defaults include other papers.

```sh
d='Simple Length-Constrained Expander Decompositions'
bash "$d/verification/release/replay.sh"
lake env leanchecker --fresh -v LengthExpander
```

The script checks the input hashes, builds the library, checks index completeness, traverses the axiom dependencies of all 684 project declarations, checks public theorem types, replays each of the 54 modules, and runs finite examples. The permitted axioms are propext, Classical.choice and Quot.sound. The second command checks the root with fresh replay.
