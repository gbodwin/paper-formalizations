# New Additive Spanner Lower Bounds by an Unlayered Obstacle Product

Lean 4 formalization of [Greg Bodwin and Gary Hoppenworth, arXiv 2207.11832v2](https://arxiv.org/pdf/2207.11832v2).

**Reconstructed edition 124R.** All six numbered theorems have Lean proofs. An [independent AI second reader](independent-reader/SIGNOFF.md) signed off on the documented scope. The [author's earlier review](REVIEW.md) predates that signoff. See the [crosswalk](CROSSWALK.md) for the exact statements, repairs and alternative arguments.

## Results

For finite simple undirected unweighted graphs, the main lower bounds hold at arbitrarily large sizes for fixed linear edge budgets. A subgraph that disconnects an originally connected request fails the distance guarantee.

| Theorem | Result | Proof |
|---|---|---|
| 1 | Logarithmic multiplicative stretch threshold | [Multiplicative](Unlayered/Multiplicative.lean#L39) |
| 2 | No additive error of order o(n^(1/7)) suffices for all pairs | [RealErrors](Unlayered/RealErrors.lean#L37) |
| 3 | Exact preservation when p² ≤ Bn, with the converse above the square-root threshold | [Preservers](Unlayered/Preservers.lean#L52) |
| 4 | For p growing faster than √n and p ≤ n² ordered requests, every fixed additive allowance fails on some instance | [RealErrors](Unlayered/RealErrors.lean#L42) |
| 5 | For sufficiently large b, a budget of bn edges forces a gap d with n ≤ (A b⁸⁰ d)⁷ for a uniform constant A | [RealBounds](Unlayered/RealBounds.lean#L25) |
| 6 | For sufficiently large fixed b, a budget of bn edges forces a gap at least b on Θᵦ(√n) requests | [RealBounds](Unlayered/RealBounds.lean#L45) |

The four main lower bounds use the [pruned construction](Unlayered/PrunedResults.lean). The [compiled dependencies](evidence/closures.log) exclude the conditional reductions in Parameters and Forcing from every headline theorem. The [numbered index](notes/index.md) and [supporting register](notes/claims.tsv) distinguish the proved statements from qualifications. For example, the endpoint arguments for Propositions 14 and 15 need corrections, and the sparse optimum in Appendix B is existential. The [new declarations](notes/additions.md) include concrete counterexamples to the stronger intermediate claims.

## Verification

The [clean build record](evidence/verify.log) includes Lean 4.34.0, nine pinned dependencies, strict compilation, the recursive axiom audit and both ordinary and fresh kernel replay. The [independent audit](independent-reader/inspection.log) covers 2,328 declarations including 1,674 theorem declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

**Replay scope.** All 124 modules and the import root were replayed. Lean filters one generated partial implementation, `Unlayered.Stretch.ball._unsafe_rec`, for [ball](Unlayered/Clusters.lean#L29). It has no other project users. Every theorem is replay-eligible. See the [filter check](independent-reader/replay-scope.log) and the [separate traversal of kernel terms](review-124R/Readback.log).

This is a standalone Lake project. The repository-level workflow checks other libraries. From this paper's directory in a fresh checkout, use the pinned Lean toolchain and run the following commands. The cache step fetches the imported Mathlib modules and their dependencies.

```bash
set -eo pipefail
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c evidence/source.sha256
lake exe cache get $(grep -h '^import Mathlib' Unlayered/*.lean | cut -d' ' -f2 | sort -u)
bash verify.sh
lake env lean -DautoImplicit=false -DwarningAsError=true Dependencies.lean
cmp evidence/dependencies.tsv independent-reader/reader-deps.tsv
python3 closure.py | cmp - evidence/closures.log
python3 review/finite.py | cmp - evidence/finite.log
lake env lean -DautoImplicit=false -DwarningAsError=true review-124R/Readback.lean
sha256sum --quiet -c SHA256SUMS
```

## Provenance

The authenticated Lean115 predecessor supplied 115 unchanged proof modules. Nine reconstructed modules cover the 54 additional names in the historical audit plus three subdivision helpers. The original historical Lean124 archive was unavailable. Its exact signatures and proof terms remain unverified. The [second-reader report](independent-reader/SIGNOFF.md) identifies the reviewed reconstruction and records the precise limits of correspondence.

| Reviewed input | Identifier |
|---|---|
| Local 124R source commit | `cff0aa48146054323b89a4b281cbd436ccd7784d` |
| Proof archive SHA-256 | `783c1f5e428605d259b66e8c5065bc4a7984e78d22c73e690e18e6923a7d16a4` |
| [Proof manifest](evidence/source.sha256) SHA-256 | `251f36b854ba56affea8a1a41246e5adad2406d791ce6848114ae6ded293bc0c` |
| Independent review archive SHA-256 | `ae2f4c9cc18a07e3d6bb5f6d4506dfd868ce42084b9bbc276aed8f2514e9741a` |

All 130 proof-manifest entries and both review directories are byte-identical to their reviewed inputs. The [archived inventory](evidence/reviewed-archive.sha256) describes the original 124R packet. The public directory has its own [checksums](SHA256SUMS) and this guide. It omits the companion snapshot, historical downloads and deployment metadata, and scripts that require those files. The historical audit is excerpted. The preserved second-reader scripts and their reproduction notes refer to the full review workspace. Use the verification commands above for this directory.
