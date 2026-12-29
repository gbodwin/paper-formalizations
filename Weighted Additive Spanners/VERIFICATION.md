# Verification record

This source package follows [Weighted Additive Spanners, arXiv 2002.07152v5](https://arxiv.org/pdf/2002.07152v5), dated 29 June 2021. The [correction ledger](CORRECTIONS.md) records the differences between the printed arguments and the proofs.

The reviewed source is pinned by a labelled UTF-8 extraction (SHA-256 `c6ec3d4006d6e3869072c7188072f20a1b8671fb596dfb2469b0ead4ce7ad09f`) and a 14-page rendering-hash list (SHA-256 `624917cbdb145ef273874a3297ce4f9873595e6ebe1fffe7412e2c622d631f63`). These identify the extracted text and renderings. A raw PDF checksum is unavailable. The conference and journal versions are outside this scope.

## Scope of prior checks

Lean 4.34.0 and mathlib `5ed2965256430c3649e86755f9576b54eca72435` are pinned. All three package configurations use warnings as errors and disable automatic implicit arguments. The recorded checks include strict builds, per-module kernel replay, fresh replay including imports, recursive axiom checks by defining module and independent mathematical source review. Only propext, Classical.choice and Quot.sound are permitted. No additional graph theorem is postulated.

| Reviewed code | Project modules | Declarations |
|---|---:|---:|
| WeightedAdditive | 41 | 1,442 |
| SpannerExec | 10 | 310 |
| AllTwo | 7 | 164 |
| AllEight | 8 | 168 |
| PairTwo | 13 | 329 |
| PairEight | 15 | 352 |
| AllFour | 18 | 315 |
| PairFour | 15 | 281 |
| Tightness | 1 | 32 |
| Adjacency, Boundary, Orientation | 3 | 145 |
| Distinct total | 131 | 3,538 |

Counts include generated and private declarations. Reused imports count once. The other 16 Lean files are audit and probe drivers. The [checksum list](SHA256SUMS) covers the source, configuration and release documentation. All 147 Lean files and the three sets of Lake configuration, lockfile and toolchain are byte-identical to the reviewed files. The nested paths retain the exact imports used for verification. Packaging verified the file bytes and import closures without repeating the Lean builds.

The project proves the internal theorem conclusions under the [stated corrections](CORRECTIONS.md). The endpoint degree observation, cited unweighted Lemma 1 and general slack reduction in Lemma 5 are available in [Boundary](Boundary.lean), [Endpoints](previous/pairwise4/WeightedAdditive/Endpoints.lean) and [RealSlack](previous/pairwise4/WeightedAdditive/RealSlack.lean). Cited historical results and comparisons, open problems, and every intermediate sentence of the cited unweighted proof are outside the coverage claim. The finite proofs do not depend on empirical experiments.
