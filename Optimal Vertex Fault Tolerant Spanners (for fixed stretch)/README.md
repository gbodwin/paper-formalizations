# Optimal Vertex Fault Tolerant Spanners (for fixed stretch)

[Lean formalization](FixedStretch.lean) of Bodwin, Dinitz, Parter and Vassilevska Williams, [arXiv 1710.03164v1](https://arxiv.org/pdf/1710.03164v1), 9 October 2017. This package consolidates the checked proof, its independent automated review and the two later proofs without changing Lean source bytes.

## What is checked

Start with [the consolidated ledger](LEDGER.md) and [the claim index](CLAIMS.tsv). The original [statement map](STATEMENT_MAP.md) and [line index](index.tsv) describe the first proof. The ledger supersedes the earlier classification of the storage footnote as context and adds the algorithmic restriction step. The [line hashes](source-ledger.txt) identify a pinned extraction of 1,753 lines. The [render hashes](pages.sha256) identify 25 pages. No raw PDF hash is claimed.

* Theorems 1 and 6 handle vertex and edge failures with positive k and f, at most f failures, and nonnegative input edges under the closed-walk convention. Appendix A uses inherited order for equal weights. See [the rerun proof](restriction/Restriction.lean) and [its review](restriction/REVIEW.md).
* Theorems 2–5 use the stated high-girth family hypothesis in general. The needed cases k = 1, 2, 3, 5 are supplied internally, with k ≥ 2 for the oracle theorems. Theorem 5 survives for each fixed f. The unweighted stretch-three result rules out the stronger uniform lower constant for actual input-edge failures and unrestricted query time. See [the proof note](UNIFORM.md) and [review](review/REVIEW.md). No corresponding weighted or larger-stretch refutation follows.
* [The storage proof](oracle/Oracle.lean) supplies the unweighted common decoder. Two endpoint labels per edge suffice. The exact coefficient-one reading fails for lossless binary storage. See [the review](oracle/REVIEW.md). The ledger distinguishes illustrative arguments from Lean declarations.

## Reproduction

Use Python 3.10+, Bash, GNU sha256sum, Lean 4.34.0 and the locked dependencies. Run from this paper directory within the repository or extracted source bundle. The destination must be new. The first command prepares and checks the inputs offline. The second uses a different destination and runs strict builds, the audits and kernel replay. It needs external access for uncached dependencies.

    python3 reproduce.py ../fixed-stretch-inputs
    python3 reproduce.py ../fixed-stretch-replay --run

The script reconstructs the original build using [the recorded config](record/lakefile.toml), the parent directory's unchanged VFTSpanners sources, license, lockfile and toolchain, and [the 74 input hashes](record/INPUTS.sha256). Only the explicit FixedStretch build target is required. No shared Lake or workflow file is modified. Within this paper directory, SHA256SUMS covers every shipped file except itself.

## Verification record

| Stage | Strict checks and replay | Scope |
|---|---|---|
| Original proof | [Build and fresh replay](verification.log) · [objects](replay-objects.sha256) · [integrity](integrity.json) | 195 VFTSpanners and 1,100 FixedStretch declarations. Fresh replay at FixedStretch includes the imported closure. |
| Fidelity | [Review.lean](review/Review.lean) · [log](review/review.log) | Direct dependency traversal of five key statements and ordinary replay of the consumer. |
| Greedy restriction | [Fresh replay](restriction/verification.log) · [consumer](restriction/check.log) | 23 declarations in Restriction. Separate strict consumer and ordinary replay. |
| Storage | [Fresh replay](oracle/verification.log) · [audit](oracle/audit.log) | 14 declarations in Oracle. Separate strict audit and ordinary replay. |

The permitted axioms are propext, Classical.choice and Quot.sound. The logs are from the verified checkpoints. Historical paths and object hashes identify those runs. No new combined kernel run is claimed. The finite diagnostics are supplemental. The independent reviews are automated. The release excludes raw article text, rendered pages, binaries, the separate interactive companion and personal receipts.
