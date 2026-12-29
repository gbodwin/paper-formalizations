# Private verification supplement for arXiv 2510.10227

**The original sharp all-real claims in Theorems 4.1 and 5.1 are false.** This supersedes the “unproved” status in the historical coverage audit. See [LengthExpander.SharpCuts.sharp_cut_counterexamples](../../LengthExpander/SharpCutCounterexamples.lean) and [the counterexamples](ARGUMENT.md) for a diagram and an alternative construction whose output slack also exceeds two.

## Source and scope

The [arXiv history](https://arxiv.org/abs/2510.10227) lists only v1, submitted October 11, 2025. The [PDF, printed page 11](https://arxiv.org/pdf/2510.10227v1#page=12) and [HTML](https://arxiv.org/html/2510.10227v1) agree on the two formulas and the condition s ≥ 2. Definitions appear on printed pages 4–7. The even/odd discussion in §3 makes an intended integer convention plausible. The counterexamples concern the unrestricted real reading. The [source manifest](../../SOURCE.json) records prior PDF and HTML digests. The new check compared the official rendered statements and version history without recomputing those binary digests.

The public [length-expander-checkpoints audit](https://github.com/gbodwin/paper-formalizations/tree/9f4a0f65466dc20d5585bb1bbedf52a19e46b499/Simple%20Length-Constrained%20Expander%20Decompositions) follows [proof commit ab37e45](https://github.com/gbodwin/paper-formalizations/commit/ab37e45d850a2cb182193cec7ab9d1ca4b6da20b) with nine documentation and companion changes. No Lean source changed between these commits. All 47 historical module hashes matched. The eight earlier semantic reports include hashes for 46 historical modules, counting dependency references. The new independent review also examined the unmatched SourceCorrections module.

## Exact boundary

Write N = |A| and R = total cost divided by total attained stage volume, with positive denominator. Keep the scaled union s/(s−1) ΣCᵢ and output (2h,(s−1)/2).

| Statement | Original | Existing Lean result with conventions |
|---|---|---|
| 4.1, output sparsity | O(s N^(2/s) R) | ≤ 512s N^(2/s) R for integral s, ≤ 512s N^(4/s) R for real s |
| 5.1, cut slack | O(s N^(2/s)) | ≤ 8s (2N)^(2/s) for integral s, ≤ 8s (2N)^(4/s) for real s |
| 1.3, arboricity | O(s n^(2/s)) | Integer theorem and rounded real theorem. Previously refuted on real inputs. |
| 1.2 and 1.4 | s n^O(1/s) growth | Preserved under the documented degree, zero-cut, positive-volume and output-parameter conventions. |

At h = 10, s = 5/2 and φ = 1 the new theorem gives arbitrarily large instances violating both rates for any proposed constant. All capacities and budgets equal one. The 4/s bounds are prior repairs. For other entries retain the [34-item inventory](../../COVERAGE_AUDIT.md), including alternative Appendix A constructions and bypassed cited background. The [Lemma 4.2 argument](LEMMA42.md) is a separate mathematical proof and has no Lean certificate here.

## Runtime

The introduction attributes fast algorithms and complexity bounds to other work. Sections 3–5 and Appendix A state no new computational running-time guarantee for producing the decomposition. The [finite maximality theorem](../../LengthExpander/FiniteTermination.lean) bounds rounds by the number of initially near ordered pairs, hence at most n². Its induction chooses an existing sparse cut by classical reasoning. There is no executable sparse-cut oracle, per-round cost, bit-complexity guarantee or verification of cited external algorithms.

## Reproduction

Use Lean 4.34.0 (293d5d0c0c3f3dded4688b3ccd6a33939ac5102b) with mathlib 5ed2965256430c3649e86755f9576b54eca72435. From the repository root with pinned dependencies available, run

```sh
d='Simple Length-Constrained Expander Decompositions'
bash "$d/verification/sharp/replay.sh"
```

The private proof checkpoint is 7030b38c3ac1a5b65d25f0c792b45ee60e054398. The module index gained one import. All 47 historical modules remain unchanged. The audit enumerates project declarations by defining module, including generated and private declarations, and checks Lean.collectAxioms recursively against propext, Classical.choice and Quot.sound.

## Local results

[Replay log](replay.log) for 7030b38c3ac1a5b65d25f0c792b45ee60e054398, exit 0. The canonical index passed. All 633 project declarations passed the allowed-axiom audit. All 48 modules passed sequential leanchecker replay, and leanchecker --fresh on the root passed with its imports. All nine finite checks passed. Historical style warnings remain. See the [independent mathematical review](REVIEW.md). Later documentation only added the explicit m > 0 qualification, the generic lemma note, this record and the corresponding hashes. No Lean files or checker commands changed.
