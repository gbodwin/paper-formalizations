# Restoration after multiple edge failures

Private candidate for Greg Bodwin and Lily Wang, [arXiv:2309.07964v2](https://arxiv.org/pdf/2309.07964v2). Greg approved the additional order for Lemma 25 and the clarifications on pages 3 and 4. In §1.3, searching subsets of F tests the restricted witness condition. An exhaustive search for Definition 1 ranges over subsets of E. The algorithmic witnesses remain subsets of F. Read [Fidelity.md](Fidelity.md) for the exact formula, counterexample and computational model, [Source.md](Source.md) for the inventory and [Repairs.md](Repairs.md) for the six approved changes. Review.md records the historical archive.

The main declarations are theorem4_upper, theorem4_lower, theorem6, theorem7, theorem8 and theorem26. Ordered.exact_minimum and Ordered.lemma25_general cover both orders of the marked edges. Ordered.overview proves the page 4 counting goal. Work.reduction24, Work.end_to_end and Work.vertices_faults verify the algorithmic work with the cited matching routine. The only external algorithm cost is the cited polynomial matching contract. The finite relaxation implementation supplies shortest distances. The measurement uses a unit-cost register model with exact real arithmetic.

## Reproduce

Use Bash, Python 3.10 or later, Git and the Lean 4.34.0 release containing leanchecker. Use the repository root, or extract the standalone source into an empty directory. The direct check needs no change to the root Lake targets. From the root containing lean-toolchain and lake-manifest.json, run the following.

```bash
lake exe cache get
bash "Improved Shortest Path Restoration Lemmas for Multiple Edge Failures/verification/check.sh"
```

To reuse the pinned clean packages from an existing installation, skip the first command and append `--packages /absolute/path/to/.lake/packages` to the second. The script creates a fresh build directory and prints its location. Reads of the dependencies use the locked package revisions. Each proof module is recompiled with autoImplicit off and warnings as errors. The import-only index is compiled separately. Each proof module is replayed with Lean's kernel. Recursive axiom checks, declaration comparisons, dependency tests, independent restatements and finite graph checks follow. No online action or publication is required once the dependencies are available.

## Scope decisions

All statements use v2. See the source register for corrections to indexing, variable names and set operations. The half-arc check is evidence against the example used for the lower bound. It does not disprove the existential theorem. The six approved changes in Repairs.md are implemented. The main mathematical statements retain their original budgets. The binary search promises a locally maximal boundary, with no global maximum claim.
