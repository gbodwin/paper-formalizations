# Folklore Sampling is Optimal for Exact Hopsets: Confirming the √n Barrier

Greg Bodwin and Gary Hoppenworth, [arXiv:2304.02193v3](https://arxiv.org/pdf/2304.02193v3), 22 April 2024.

Lean proves finite versions of the main bounds end to end. The lower bounds use a deterministic construction with a dyadic schedule and a charging argument. They use no unproved geometric or probabilistic results. The [proof guide](cp9/Review.md) explains the construction and the translation to the asymptotic claims. The improvements below refer only to this version of the paper.

## Main results

Here `n` counts vertices, `p` bounds the number of added edges and `D` is the hop bound. Each lower bound constructs the graph before quantifying over all admissible augmentations.

| Result | Source and scope |
| --- | --- |
| Theorems 1 and 3 | [Sampling](cp9/Sampling.lean), [shortcut and approximation bounds](cp9/Folklore.lean), [attainment](cp9/Attainment.lean). Directed reachability and nonnegative real weights. At `p = n` the bound is O(√n log n). |
| Theorems 5 and 7 | [Exact hopsets](cp9/Results.lean). Positive integer weighted undirected examples force `n² ≤ 10240 p D²` for every n ≥ 2 and p ≥ 1. |
| Theorems 6 and 8 | [Directed shortcuts](cp9/Corollary.lean). With A = 64⁴ · 160³ the bounds are `n⁴ ≤ A p³ D⁴` and, whenever n ≤ ap, `n⁵ ≤ A a p⁴ D⁴`. These imply both regimes in v3. |
| Corollary 1 | [Unit weights](cp9/Corollary.lean). With budget Cn the bound is `n ≤ A (2C)³ D⁴`. |
| Fixed multipliers in O(p) | [Uniform witnesses](cp9/Multipliers.lean). One graph handles all factors through t. Taking t = floor(log₂ n) + 1 eventually covers every fixed factor. |

## Corrections and limits

The [source register](cp9/Register.md) identifies two definitions and all 30 numbered results by page and line. The [coverage report](cp9/Status.md) and [independent AI review](cp9/Independent.md) describe each formal statement and its hypotheses. The report retains its original checkpoint heading.

* The uniform versions of Lemmas 1 and 6 are false. At p = 1 even one used vertex contradicts the claimed vertex load for large n. Lemma 1 also fails at p = n². See [obstructions](cp9/Scope.lean) and [corrected statements](cp9/LocalRepair.lean). The layer scale in the corrected ranges is Θ(max(n/p, n/√(p log n))). Lemma 6 uses directed chains with an explicit count of isolated vertices. The dense case of Theorem 7 is proved separately.
* Lemma 10 counts a split or termination before conditioning on survival. A [boundary example](cp9/boundary_example.py) shows why counting only distinct actual successors can fail. See [the correction](cp9/Boundary.lean).
* [Lemma 7](cp9/Layers.lean) and [Lemma 13](cp9/Appendix.lean) have direct finite proofs. The eight propositions and Lemmas 2–5 and 9–12 have local proofs with explicit hypotheses, including the correction above. These do not assemble the paper’s full random process. [Theorems 2 and 4 and Lemma 8](cp9/Cited.lean) are cited background statements. The proofs of the main results are independent of them.

## Reproduction

[Download the original CP9 archive](BH-v3-CP09.tar.gz) or use the byte-identical files under [cp9](cp9/). Archive SHA-256 is `84a1037e5e85420786d3ceb6d4a4d7e668a859a494207aad3a01df195327fecc`.

Run from this paper directory with elan, Python 3, and the standard Unix tools available.

```bash
echo '84a1037e5e85420786d3ceb6d4a4d7e668a859a494207aad3a01df195327fecc  BH-v3-CP09.tar.gz' | sha256sum -c -
cd cp9
sha256sum -c ARCHIVE_CONTENTS
lake update
lake exe cache get
lake env bash check.sh
```

[Recorded replay](cp9/replay.txt) covers 46 modules and 157 named theorems with Lean 4.34.0 and [pinned mathlib](cp9/lakefile.toml). The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The replay uses Lean’s kernel relative to imports. The separate mathematical review was performed by an AI reviewer with access to earlier notes.
