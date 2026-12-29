# Simple Length-Constrained Expander Decompositions

Private proof package for Greg Bodwin, Bernhard Haeupler, D Ellis Hershkowitz and Zihan Tan, [arXiv 2510.10227v1](https://arxiv.org/abs/2510.10227v1).

**Private verification with one remaining main-statement decision.** Greg approved the exponent 1/r, r = floor((s+1)/2), in Theorems 1.3, 4.1 and 5.1 for all real s ≥ 2. Lemma 4.2 keeps 8α. The integer strengths and simplified s n^O(1/s) bounds are preserved. A nonzero decomposition now follows whenever one can fit the budget. The literal requirement fails in two degenerate cases.

[Companion correction ledger](CORRECTION_LEDGER.md) · [Inventory of all 34 numbered entries](verification/release/INVENTORY.md) · [Source review](verification/release/SOURCE_REVIEW.md) · [Independent review](verification/release/REVIEW.md)

**Pending exception to Definition 2.13.** For decomposition outputs only, permit the zero function when E is empty, or when |A| = 0 and all edges have positive capacity. In each case no nonzero output is possible under the cost requirement. The package documents this proposed exception separately. It also identifies false Appendix claims and gives an alternative proof of the original Lemma 4.2.

## Exact guarantees

Use the paper's finite simple undirected graph, nonnegative edge lengths ℓ, polynomially bounded integral capacities U, nonnegative integral node weights A bounded by capacity-weighted degrees, h ≥ 1, s ≥ 2 and φ > 0. Put N = Σᵥ A(v) and t = 2r. The cost of a nonnegative cut C is Σₑ Uₑ C(e). Application at scale b adds bC to the lengths. A demand is integral and ordered, with incoming and outgoing totals separately bounded by A.

* **1.3.** An arbitrary n-vertex s-parallel-greedy graph admits a partition into at most **ceil(8r n^(1/r)) forests**. The [checked proof](LengthExpander/RadiusPartition.lean) uses the exact unit-hop threshold floor(s) and the inequality 2r ≤ floor(s)+1. It does not require bipartiteness. At s = 5/2 all singleton insertions of K(a,a) qualify, yet at least a²/(2a−1) forests are necessary, disproving the original unrestricted exponent.
* **4.1.** Given finite cuts C₁,…,Cₖ, let T be their total cost. At stage i the starting lengths are ℓ + hs Σⱼ<ᵢ Cⱼ. Let Mᵢ be the maximum demand size on pairs at distance ≤ h there and > hs after applying Cᵢ at scale hs. Suppose M = Σᵢ Mᵢ > 0. The cut (s/(s−1)) Σᵢ Cᵢ is sparse at h′ = 2h, s′ = (s−1)/2 with sparsity at most **512t N^(1/r) T/M**. No individual sparsity assumption is needed. The parameter φ is unused.
* **4.2.** If every N-vertex s-parallel-greedy graph has arboricity at most α, the same prescribed cut has sparsity at most **8α T/M**. The [new proof](verification/release/GENERIC_PROOF.md) only requires the arboricity hypothesis at N.
* **5.1.** Allowing zero in the base proof, there is a cut C of cost ≤ κφN with **κ = 8t (2N)^(1/r)** such that at lengths ℓ + hsC there is no (h,s)-length φ-sparse cut respecting A. The proof returns the unscaled sum of a finite maximal sequence. The [new nonzero refinement](LengthExpander/NonzeroOutput.lean) gives an actual nonzero cut with slack κ+δ for any δ > 0 exactly when an edge exists and either N > 0 or some edge is free. The budget is unchanged at N = 0. The approved corrected big-O estimate holds with this refinement on every feasible input.

[Lean for 4.1 and 5.1](LengthExpander/RoundedCutBounds.lean) · [Lean for 4.2](LengthExpander/GenericUnion.lean) · [Original statements, diagram and counterexamples](CORRECTION_DECISION.md)

Since t ≤ s+1 and 1/r ≤ 3/s, both losses have the stated asymptotic form. Even integers keep 2/s and odd integers get 2/(s+1). For unit capacities and degree budgets N = 2m ≤ n². The proofs use the original real scale hs throughout.

**Conventions.** Sparsity has a positive volume denominator. The sparse sequence in 1.4 is nonempty. The output formula in 1.4, 4.1 and 4.2 is evaluated even if s′ < 2. The union is nonzero on an actual edge. The Lean statements are for finite lists. A separate argument in the ledger covers convergent infinite sums.

## Evidence and limits

* [Inventory of all 34 numbered entries](verification/release/INVENTORY.md) and [JSON index](verification/release/inventory.json) distinguish literal, conditional, corrected and false claims.
* [Source review](verification/release/SOURCE_REVIEW.md) covers the two sum-of-ratios mistakes, odd sampling, maximality, Appendix examples, normalization and runtime scope. The valid step in both proofs is to sum Tᵢ ≤ φMᵢ before dividing by M. Existence is classical. No efficient algorithm is certified.
* [Clean build](verification/release/clean.log), [recursive audit and individual replays](verification/release/replay.log), [direct dependency traversal](verification/release/direct.log), [fresh replay](verification/release/fresh.log) and [input hashes](verification/release/sources.sha256) cover proof commit `2e8a36c24f82debd7321edf597e84b5444798090`, based on `098eae77a4890aa5c7723e2fb067632b6c558639`. All 54 prior proof modules are unchanged. The new module verifies the exact nonzero condition.
* The independent [direct audit](verification/release/DirectAudit.lean) walks 21,180 reachable constants through the kernel environment, including types and bodies, without importing cached axiom summaries as evidence. Both checks allow only propext, Classical.choice and Quot.sound. [Finite source examples](verification/release/check_source_examples.py) are supplemental checks outside Lean.
* The older top-level Markdown files other than this README and the correction ledger, [SOURCE.json](SOURCE.json) and evidence outside `verification/release` record earlier checkpoints. Their statuses, hashes, scripts and reviews apply to their respective versions. The inherited PDF and HTML digests were not freshly computed.

## Reproduce

From the repository or extracted package root, use Lean 4.34.0 with the supplied Lake manifest and mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. If dependencies are absent, obtain them with `lake exe cache get`. Use the named target in this package because the original Lake defaults include other papers.

```sh
d='Simple Length-Constrained Expander Decompositions'
python3 "$d/verification/release/validate.py"
bash "$d/verification/release/replay.sh"
lake env lean "$d/verification/release/DirectAudit.lean"
lake env leanchecker --fresh -v LengthExpander
python3 "$d/verification/release/check_source_examples.py"
```

The Python validator checks the saved evidence against the exact module set and both audit counts. The replay script checks the input hashes, builds the library, checks index completeness, traverses the axiom dependencies of all 692 project declarations, checks public theorem types, replays each of the 55 modules, and runs finite examples. The permitted axioms are propext, Classical.choice and Quot.sound. The additional commands perform a direct axiom check, fresh kernel replay of the root, and exact finite examples.
