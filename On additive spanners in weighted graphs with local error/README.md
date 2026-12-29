# On additive spanners in weighted graphs with local error

Lean 4.34.0, pinned to [arXiv 2103.09731v2](https://arxiv.org/pdf/2103.09731v2), 8 May 2021. This standalone project can live under its paper title in the paper-formalizations repository. Run all commands from this directory. The toolchain and mathlib revision agree with the template checkout.

## What is checked

* [Line-by-line scope ledger](audit/LEDGER.md) for definitions, seven headline conclusions, twelve numbered lemma scopes, unnumbered arguments, repairs, examples and exclusions. The [reviewer notes](audit/REVIEW.md) identify the precise scope of the new proofs.
* [Statement map](docs/statement-map.md) and [mathematical qualifications](docs/final-ledger.md). The spanners work for every shortest tie in positive real-weight finite simple graphs. Lightness assumes a nonempty connected host and uses weight inequalities even on a singleton.
* [Correction to 1.5](docs/corrected.md). Both samples use clipped probabilities and independent redraws above four times their means. The protected second hit avoids assuming post-filter independence. The earlier mean caps and their constants are separate. The corrected edge count on every draw satisfies |E|⁵ ≤ (3846400 j)⁵ n⁷. With j=floor(log₂(n²))+1+(p+1) the packed program has simultaneous failure probability at most 2^(−p).
* [Construction costs](docs/runtime.md). The five abstract constructions have positive-rational algorithms with explicit polynomial operation bounds. The model specifies the primitive operations and finite word supply. It makes no claim about physical entropy, total bit complexity or machine time.

## Reproduction

The two roots are SourceAudit, which imports the complete 178-module PaperLab 18 development and four supplementary proofs, and SourceAudit.Roots for the exact tree-purchase count. Import both for the entire project. The common [audit entry point](scripts/AuditAll.lean) checks every declaration by defining module, including private and generated names, against propext, Classical.choice and Quot.sound. The [reference tables](audit/support.tsv) and [earlier index](verification/crosswalk.tsv) use the same declaration inventory.

    python3 scripts/check_release.py
    lake build +SourceAudit +SourceAudit.Roots
    bash scripts/verify_release.sh

The first command verifies hashes and module coverage offline. The full script requires the pinned Lean toolchain and dependencies, Python 3, Bash and diff. For a clean check, start from a new extraction without any build cache. Fresh kernel replay may take several minutes. The historical notes refer to earlier test programs and verification logs. This compact project keeps proof sources, independent contracts, the current checks and the relevant records. The full earlier private proof archive is identified by SHA-256 in the audit record.

The [source receipt](docs/source.md) pins a versioned web extraction. Given that exact labeled extraction, run python3 scripts/check_source.py followed by its path. Neither the extraction nor original PDF bytes are redistributed. No PDF byte hash is claimed.
