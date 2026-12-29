# Vertex Fault-Tolerant Emulators

[Greg Bodwin, Michael Dinitz and Yasamin Nazari, arXiv 2109.08042v2](https://arxiv.org/pdf/2109.08042v2) · [Lean formalization](CP28/VFTEmulators/Paper.lean) · [Statement map](CP28/CROSSWALK.md) · [Download CP28](VFT-2109.08042v2-cp28.tar.gz)

This release preserves the [reviewed CP28 project](CP28/) byte for byte, including its original candidate labels. The [statement map](CP28/CROSSWALK.md) identifies corrections and counterexamples to intermediate claims. The proofs preserve the fixed-k size exponents and stretch bounds.

- **Theorem 1.1.** The exact online insertion test gives stretch 2k−1 on every random tape. The size bound fails with probability at most (n+1)⁻⁷ per fixed path convention. A separate polynomial construction uses the corrected weight-sublevel test and bounded random bits, with failure at most 2(n+1)⁻⁷. Both have explicit dependence 2^{O(k log k)}. Algorithm 2 specifies odd k, and the proof also covers even k.
- **Theorem 1.3.** The lower bound for every sufficiently large n assumes dense graphs of girth at least 2k+2 at every sufficiently large exact order, with constants allowed to depend on k. The literal infinite-family assumption gives a separate, more limited result.

## Verification

Use the [standalone instructions](CP28/README.md#verification) inside `CP28` with Lean 4.34.0. The repository root workflow checks its pre-existing libraries. The emulator project has its own [verification script](CP28/verify/run.sh), [record](CP28/evidence/verification.json) and [independent review](CP28/evidence/REVIEW.md).

| File | SHA-256 |
| --- | --- |
| [Archive](VFT-2109.08042v2-cp28.tar.gz) | `eab24903fd649564b6a84b534798ec4660a7a6a89d3f5f394088975b19401740` |
| [Manifest](CP28/MANIFEST.json) | `5b8fce86a8dfd68d1a6aa96f8a106707858bb66f48194e16f36c4e4a74fb7970` |
| [File checksums](CP28/SHA256SUMS) | `35552d07f077ba219930e459908a4bb7d483d3da825fcdc4e5a8ffcfaf898193` |
