# Independent comparison of the final extensions

These are summaries of read-only reviews by a second AI reader against [v2, sections 3, 5 and 7 and Appendix A](https://arxiv.org/pdf/2207.11832v2). Earlier reviews cover the preceding modules. Source comparison and kernel verification are separate checks.

## Pruning extension

The reader checked all 118 manifest entries, 112 imports and 676 explicit theorem declarations at SHA-256 a4492c6cd4e6da94d1ff6ec1cb982546e0d922eb8d380545a5ddf246cbfe1f55. The reader found that the original graph restores all inner copies, the active subtype retains exactly the copy vertices and used subdivision vertices, and pruning preserves the canonical walks and their edge sets. The partition, density, budget transfer, quantifiers and exponents were consistent. The reader identified two limitations at this stage. Generic before_pruning still assumed geodesicity, and the real-parameter theorems still used witnesses with isolated slots.

## Follow-up on 113 modules

The reader verified all 119 entries of the manifest 9ae11688d6fcd126e92566614bc87c87a9bc48997bc27cee2716412f112a0459 and counted 113 imports and 681 explicit theorem declarations. The proof of simple_any now establishes simplicity by counting distinct visited vertices. The reader confirmed that lemma4_any works for every plugging bijection and the real results use Round.Pruned. The remaining concern for the generic Lemma 4 was the assumption that connectors be no longer than their matched inner paths.

## Follow-up on 115 modules

The reader checked all 121 entries of the manifest bb75737af020517bc787dfe1abdbf0aec3feec7b24b833d8dee75764b0ccab7c. No substantive issue was found in GeneralGrid and Circular. The stronger lemma4_general removes the relative-length assumption and allows odd dimensions and one-edge connectors. Radii and heights must be at least two, and the connector length must fit the subdivision budget. The positive floor convention meets this bound.

The reader confirmed the scope of lemma20_all, which allows the empty set below radius 10⁹, and lemma7_circular, which covers sectors crossing angle zero and includes the necessary additive one. The first-octant property used in the angular interpretation can be read from the proof via Shell.fits and Suitable.angle_range. It is implicit in the construction and is not a separate conjunct of lemma7_circular.
