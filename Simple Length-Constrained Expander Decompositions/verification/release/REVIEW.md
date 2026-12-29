# Independent source review record

The following summarizes the independent read-only Codex reviews. The reviewer consulted [arXiv v1](https://arxiv.org/html/2510.10227v1), compared the mathematical hypotheses and conclusions with Lean, and did no proof editing or compilation. The build, recursive axiom audit and replay are separate evidence.

## Five additional modules

**Pass for the exact generic Lemma 4.2.** The role count retains a quarter of the units on average. Every selected graph is on exactly |A| vertices, with the inherited real parallel-greedy property. Hall's theorem yields an integral demand as large as the nonisolated vertex count. The assumed forest bound implies M ≤ 4 floor(α) W and scaling costs at most 2T. Strict separation, positive denominator, both budgets, and the absence of an assumption at twice the order were checked. This review covered the three files before commit. Their hashes remained unchanged at the proof checkpoint.

**Pass for RadiusPartition and SourceDetails at c42855bb65534373fc99e7ad3b9dab909d7eae2a.** The radius theorem covers arbitrary finite simple graphs and supplies an actual partition with the stronger odd bound. Applying this as an author correction to 1.3 is a separate decision. The partial separated volume matches Definition 2.8. The A.4 proof accepts arbitrary supplied matchings covering nonroot vertices under the stated endpoint condition. It does not generate a rooted tree. The A.6 arithmetic is conditional on exact edge counting.

| Reviewed Lean file | SHA-256 |
|---|---|
| SupportDispersion.lean | 2acaaf14bd064116a41a2f5e6e637ec481f5b9fd71b6fb8d7fef7a498fa615fa |
| RoleSelection.lean | 9908d4fd0becb3a2489f7482762187fbc4a272519f9561754b1df8867ce91edc |
| GenericUnion.lean | ecdcb8bc846602781774b465cc77fe87cd861bb005c3eda3def1b1cc03704a5d |
| RadiusPartition.lean | f0536c81352eaf6a579d187ef01b5596a4d884df15e37a2be808bd880883e157 |
| SourceDetails.lean | a42cf91a78d716bdf25df83df4a6984431254325aaae9a658e4c91e3d1965076 |

## Remaining qualifications

The independent reviewer checked the two occurrences of the faulty sum-of-ratios inference and the counterexamples for A.1, A.5, A.6 and A.7. The reviewer identified the odd sampling boundary and the need for a separate low-density case. These findings are discussed in the [source review](SOURCE_REVIEW.md). The earlier [rounded-cut review](../rounded/REVIEW.md), [sharp-bound counterexample review](../sharp/REVIEW.md) and eight historical JSON reports remain available. Historical reports describe their own checkpoints, not all new material.
