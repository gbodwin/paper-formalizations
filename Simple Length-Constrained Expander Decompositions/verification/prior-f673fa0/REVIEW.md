# Independent source review record

The following summarizes the independent read-only Codex reviews. The reviewer consulted [arXiv v1](https://arxiv.org/html/2510.10227v1), compared the mathematical hypotheses and conclusions with Lean, and did no proof editing or compilation. The build, recursive axiom audit and replay are separate evidence.

## Review after approval of Theorem 1.3

**Independent read-only review passed for the corrected main results.** At `098eae77a4890aa5c7723e2fb067632b6c558639` the reviewer compared the [v1 text](https://arxiv.org/html/2510.10227v1) with the full statement inventory, the 54 existing modules, the parent manifest and the original audit method. All 34 labels were accounted for. The reviewer confirmed the approved exponent in Theorems 1.3, 4.1 and 5.1 and the original constant in 4.2, subject to the disclosed domains. The source rendering used for this comparison had SHA-256 `76acc7d90e59c9e1cfaafa0d81db211066444c041fa3ca50aa04459fd87524de`. This fingerprints the review text, including rendering metadata. The publisher's raw HTML and PDF bytes were not rehashed.

**Nonzero refinement and second audit passed.** At `2e8a36c24f82debd7321edf597e84b5444798090` the reviewer checked the only additional proof module, the updated index and 63 source manifest entries, and the clean build record. The nonzero equivalence holds for any positive addition to the slack. Output positivity is established on actual graph edges even at output slack below one. The [direct audit](DirectAudit.lean) follows definitions, theorems, opaque bodies, types and inductive constructors in the checked environment. It independently resolves 21,180 reachable constants from 692 project roots with only propext, Classical.choice and Quot.sound. This complements the standard transitive check in [Audit.lean](../Audit.lean), which can use Lean's imported axiom summaries. The reviewer assessed the methods and logs without rebuilding. The final individual and fresh replay runs are separate evidence collected after review.

The reviewer checked the [ledger](../../CORRECTION_LEDGER.md), the 34 updated inventory entries, supplemental examples and the convergent-sum argument. The latter is mathematical only. Three wording fixes were made after review. The README specifies the approved corrected asymptotic estimate. The ledger now explicitly requires each demand to respect A, be near at its own stage and be strictly separated. The source review clarifies that both erroneous occurrences of the prefix sum use Σⱼ<ᵢ Cⱼ. No Lean content changed.

| Artifact | SHA-256 |
|---|---|
| NonzeroOutput.lean | 364de0909b48ecf8ed7d1d612ff4d8c2414061d22234b66e8c3e645ee2630d04 |
| DirectAudit.lean | 86e72a94c46ebda64c7a2153517a91451cf94138af278258c4b1c6b6c5ab5f5e |
| Correction ledger as reviewed | 392cd60e260b3078073cf7fee4f3fc992ac56004b2561c432c5fe460975c3a4e |
| Correction ledger with the requested definition of Mᵢ | d2c8406b0eeb5bf4f50707fa57487c4503e01b71c1b46ae48fa0aceec5ddc619 |

The reviewer found no new proof defect. Universal certification of the literal text remains impossible. The minimal zero-output exception is awaiting author approval. Invalid auxiliary claims are recorded separately, with a replacement proof of 4.2.

## Earlier review of the five modules introduced at c42855b

**Pass for the exact generic Lemma 4.2.** The role count retains a quarter of the units on average. Every selected graph is on exactly |A| vertices, with the inherited real parallel-greedy property. Hall's theorem yields an integral demand as large as the nonisolated vertex count. The assumed forest bound implies M ≤ 4 floor(α) W and scaling costs at most 2T. Strict separation, positive denominator, both budgets, and the absence of an assumption at twice the order were checked. This review covered the three files before commit. Their hashes remained unchanged at the proof checkpoint.

**Pass for RadiusPartition and SourceDetails at c42855bb65534373fc99e7ad3b9dab909d7eae2a.** The radius theorem covers arbitrary finite simple graphs and supplies an actual partition with the stronger odd bound. The author subsequently approved this exponent in 1.3. The partial separated volume matches Definition 2.8. The A.4 proof accepts arbitrary supplied matchings covering nonroot vertices under the stated endpoint condition. It does not generate a rooted tree. The A.6 arithmetic is conditional on exact edge counting.

| Reviewed Lean file | SHA-256 |
|---|---|
| SupportDispersion.lean | 2acaaf14bd064116a41a2f5e6e637ec481f5b9fd71b6fb8d7fef7a498fa615fa |
| RoleSelection.lean | 9908d4fd0becb3a2489f7482762187fbc4a272519f9561754b1df8867ce91edc |
| GenericUnion.lean | ecdcb8bc846602781774b465cc77fe87cd861bb005c3eda3def1b1cc03704a5d |
| RadiusPartition.lean | f0536c81352eaf6a579d187ef01b5596a4d884df15e37a2be808bd880883e157 |
| SourceDetails.lean | a42cf91a78d716bdf25df83df4a6984431254325aaae9a658e4c91e3d1965076 |

## Remaining qualifications

The independent reviewer checked the two occurrences of the faulty sum-of-ratios inference and the counterexamples for A.1, A.5, A.6 and A.7. The reviewer identified the odd sampling boundary and the need for a separate low-density case. These findings are discussed in the [source review](SOURCE_REVIEW.md). The earlier [rounded-cut review](../rounded/REVIEW.md), [sharp-bound counterexample review](../sharp/REVIEW.md) and eight historical JSON reports remain available. Historical reports describe their own checkpoints, not all new material.
