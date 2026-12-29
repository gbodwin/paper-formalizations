# Simple Length-Constrained Expander Decompositions

Private proof package for Greg Bodwin, Bernhard Haeupler, D Ellis Hershkowitz and Zihan Tan, [arXiv 2510.10227v1](https://arxiv.org/abs/2510.10227v1).

**The approved main results are verified in Lean.** For real s ≥ 2 write r = floor((s+1)/2) and t = 2r. Greg approved the exponent 1/r in Theorems 1.3, 4.1 and 5.1 and the exact exception in Definition 2.13. Lemma 4.2 retains 8α. The proofs preserve the real scale hs, the stronger odd integer results and the headline s n^O(1/s).

[Companion correction ledger](CORRECTION_LEDGER.md) · [Inventory of all 34 numbered entries](verification/release/INVENTORY.md) · [Source review](verification/release/SOURCE_REVIEW.md) · [Independent review](verification/release/REVIEW.md)

**Approved Definition 2.13.** A decomposition may be identically zero only on an edgeless graph or when |A| = 0 and all edges have positive capacity. The [formal predicate and proof](LengthExpander/ApprovedDecomposition.lean) show zero on E is forced exactly in those two cases. With a free edge and zero node budget a nonzero cut is still required. The ordinary cut definition is unchanged.

## Exact guarantees

Use the paper's finite simple undirected graph, nonnegative edge lengths ℓ, polynomially bounded integral capacities U, nonnegative integral node weights A bounded by capacity-weighted degrees, h ≥ 1, s ≥ 2 and φ > 0. Put N = Σᵥ A(v). The cost of a nonnegative cut C is Σₑ Uₑ C(e). Application at scale b adds bC to the lengths. A demand is integral and ordered, with incoming and outgoing totals separately bounded by A.

* **1.2.** With unit capacities and original degree weights there is a decomposition costing at most **36t n^(4/t) φm**, nonzero for every m > 0. For m = 0 the cost inequality still holds.
* **1.3.** An arbitrary n-vertex s-parallel-greedy graph admits a partition into at most **ceil(8r n^(1/r)) forests**. The [checked proof](LengthExpander/RadiusPartition.lean) uses the exact unit-hop threshold floor(s) and the inequality 2r ≤ floor(s)+1. It does not require bipartiteness. At s = 5/2 all singleton insertions of K(a,a) qualify, yet at least a²/(2a−1) forests are necessary, disproving the original unrestricted exponent.
* **1.4.** A nonempty sparse sequence at unit capacities and original degrees gives the prescribed nonzero union with loss at most **2048s n^(8/s)** for real s and **2048s n^(4/s)** for integer s.
* **4.1.** Given finite cuts C₁,…,Cₖ, let T be their total cost. At stage i the starting lengths are ℓ + hs Σⱼ<ᵢ Cⱼ. Let Mᵢ be the maximum demand size on pairs at distance ≤ h there and > hs after applying Cᵢ at scale hs. Suppose M = Σᵢ Mᵢ > 0. The cut (s/(s−1)) Σᵢ Cᵢ is sparse at h′ = 2h, s′ = (s−1)/2 with sparsity at most **512t N^(1/r) T/M**. No individual sparsity assumption is needed. The parameter φ is unused.
* **4.2.** If every N-vertex s-parallel-greedy graph has arboricity at most α, the same prescribed cut has sparsity at most **8α T/M**. The [new proof](verification/release/GENERIC_PROOF.md) only requires the arboricity hypothesis at N.
* **5.1.** For every fixed b > 8 there is an approved decomposition C of cost ≤ κφN with **κ = b t (2N)^(1/r)**. At lengths ℓ + hsC there is no (h,s)-length φ-sparse cut respecting A. The [auxiliary estimate](LengthExpander/RoundedCutBounds.lean) with coefficient 8 uses the unscaled maximal sum and permits zero more broadly. The final proof first makes a positive increase whenever necessary, then solves at the perturbed lengths.

[Lean for 1.2 and 5.1](LengthExpander/ApprovedDecomposition.lean) · [Lean for 4.1](LengthExpander/RoundedCutBounds.lean) · [Lean for 4.2](LengthExpander/GenericUnion.lean) · [Original statements, diagram and counterexamples](CORRECTION_DECISION.md)

Since t ≤ s+1 and 1/r ≤ 3/s, the losses have the stated asymptotic form. Even integers keep 2/s and odd integers get 2/(s+1). For unit capacities and degree budgets N = 2m ≤ n². The proofs use the original real scale hs throughout.

**Conventions.** Sparsity has a positive volume denominator. The sparse sequence in 1.4 is nonempty. The output formula in 1.4, 4.1 and 4.2 is evaluated even if s′ < 2. The union is nonzero on an actual edge. The Lean statements are for finite lists. A separate argument in the ledger covers convergent infinite sums.

## What the certificate excludes

[Appendix A.6 and A.7 fail literally](CORRECTION_LEDGER.md). The former can count a repeated edge multiple times. The latter compares arbitrary witnesses with a maximum, and strict separation can fail under original-graph nearness alone. The verified proof of 4.2 uses selected directed copies and an integral demand from Hall’s theorem. It requires neither of those claims. The cited Nash–Williams characterization, external algorithmic results and the informal flow equivalence are outside this Lean proof. The inventory records the precise scope of each internal result, including the positive-order condition on 3.4 and the supplied tree matching data in A.4.

## Evidence and limits

* [Inventory of all 34 numbered entries](verification/release/INVENTORY.md) and [JSON index](verification/release/inventory.json) distinguish literal, conditional, corrected and false claims.
* [Source review](verification/release/SOURCE_REVIEW.md) covers the two sum-of-ratios mistakes, odd sampling, maximality, Appendix examples, normalization and runtime scope. The valid step in both proofs is to sum Tᵢ ≤ φMᵢ before dividing by M. Existence is classical. No efficient algorithm is certified.
* [Clean build](verification/release/clean.log), [recursive audit and individual replays](verification/release/replay.log), [direct dependency traversal](verification/release/direct.log), [fresh replay](verification/release/fresh.log) and [input hashes](verification/release/sources.sha256) cover proof commit `f2e1b17ef74eb1e5522061a21d02c7f40a3c3b6d`, based on `f673fa07f0dea0f1fd8dde2b53c5a0123149f420`. All 55 prior proof modules are unchanged. The additional module implements the approved definition and applies it to 5.1 and 1.2.
* The independent [direct audit](verification/release/DirectAudit.lean) walks 21,193 reachable constants through the kernel environment, including types and bodies, without importing cached axiom summaries as evidence. Both checks allow only propext, Classical.choice and Quot.sound. [Finite source examples](verification/release/check_source_examples.py) are supplemental checks outside Lean.
* The other historical Markdown files and evidence outside `verification/release` record earlier checkpoints. Their statuses, hashes, scripts and reviews apply to their respective versions. The inherited [PDF and HTML digests](SOURCE.json) were not freshly computed.

## Reproduce

From the repository or extracted package root, use Lean 4.34.0 with the supplied Lake manifest and mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. All nine [dependency revisions](verification/release/dependencies.tsv) matched the manifest with no tracked local changes. The project build began with no local build directory and reused the pinned dependency cache. If dependencies are absent, obtain them with `lake exe cache get`. Use the named target in this package because the original Lake defaults include other papers.

```sh
d='Simple Length-Constrained Expander Decompositions'
python3 "$d/verification/release/validate.py"
bash "$d/verification/release/replay.sh"
lake env lean "$d/verification/release/DirectAudit.lean"
lake env leanchecker --fresh -v LengthExpander
python3 "$d/verification/release/check_source_examples.py"
```

The Python validator checks the saved evidence against the exact module set and both audit counts. The replay script checks the input hashes, builds the library, checks index completeness, traverses the axiom dependencies of all 703 project declarations, checks public theorem types, replays each of the 56 modules, and runs finite examples. The permitted axioms are propext, Classical.choice and Quot.sound. The additional commands perform a direct axiom check, fresh kernel replay of the root, and exact finite examples.
