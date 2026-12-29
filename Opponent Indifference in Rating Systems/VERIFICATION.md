# Source and verification record

The target is [arXiv:2209.03950v3](https://arxiv.org/pdf/2209.03950v3). The SHA-256 of the 22-page text extraction used for the crosswalk is `2eab0dbf79aa7eab78a25f2cf1a7cea80f2d858c167c95e932632132f49be6b1`. It covers the reader’s UTF-8 lines L0 through L1001 including page locators and one LF per line. The digest identifies this extraction only.

## Reviewed sources

| Artifact | SHA-256 |
|---|---|
| Original companion ZIP | `74a1600ab5b8a583fb0f1e7f456bf1779a56fba13ccfaff0ab19368fe5054c29` |
| Expanded Lean project | `11794a81bea679183fe9f6bd41dd034a8ca0c945fb808a785f3c69b93240309e` |
| Reviewed project with approved correction | `f10144d31487fa15e6b857889fdc3538eff5fa34c8ce84da529cf4d0fba8763e` |
| Second mathematical review | `5e7d6bccbaa9c7e9c100a2b70155a5c5833991df6dc61ddaa5dcb7c7489fcf14` |
| Review of the approved statement and witness | `fb1215cb36e893206e0836081164c4c8d5bb5dad2446973c04a5427203e2f0cb` |

A separate AI reviewer compared the mathematical statements with the paper and independently checked the examples, failure cases and repairs. The reviewer inspected the recorded verification evidence. The kernel checks were performed by the builder. The review covers the mathematical content of the original expanded project and both supplemental proof files. It does not assert a separate third-party kernel implementation.

The 22 Lean files in this directory are byte-identical to those in the reviewed project. This includes all twelve original proof modules, the four additions, library index and checker, plus the two supplemental proofs and their checkers. The local Lake source directory and verification scripts reflect this directory layout. The checksums in [SHA256SUMS](SHA256SUMS) include the adaptation and the original verification logs.

## Recorded checks

Lean 4.34.0 commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` and mathlib `5ed2965256430c3649e86755f9576b54eca72435` were pinned. The logs below correspond to the archived files before repackaging. Counts include generated declarations.

| Checked unit | Declarations | Theorem declarations | Evidence |
|---|---:|---:|---|
| OpponentIndifference | 323 | 263 | [Full log](evidence/full.log) |
| Approved | 11 | 9 | [Full log](evidence/approved.log) |
| Spread | 23 | 20 | [Full log](evidence/spread.log) |

All three units passed the strict build, axiom audit, module replay, trust-zero import and fresh kernel replay. [Finite rational checks](check_examples.py) give additional numerical tests. They do not establish general claims.
