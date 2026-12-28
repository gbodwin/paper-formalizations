# Very Sparse Additive Spanners and Emulators

Greg Bodwin and Virginia Vassilevska Williams · [arXiv 1505.05630v1, 21 May 2015](https://arxiv.org/pdf/1505.05630v1) · ITCS

All three existence bounds are proved in Lean. Two unrestricted lemmas and the universal error guarantee for the printed second construction have counterexamples. The [proof map](docs/crosswalk.md) connects each result and correction to the pinned text. See the [fidelity review](docs/fidelity.md) for the exact qualifications and the [counterexamples](docs/review.md) for the constructions.

## Main results

For an arbitrary finite simple undirected graph on n ≥ 1 vertices, write L = 1 + ⌊log₂ n⌋ and R = 4(1 + ⌊log₂(n+1)⌋). The bounds are uniform in real ε over the indicated closed intervals.

| Result in [Tradeoffs.lean](SparseV1/Tradeoffs.lean) | ε | Edge bound | Additive error bound |
|---|---|---|---|
| Theorem 1 · first_tradeoff | [0,1] | 16 n^(1+ε) | 6(2L+8) n^((1−ε)/2) |
| Theorem 2 · emulator_tradeoff | [0,1/5] | (16+20R²) n^(1+ε) | (132L+562) n^((1−2ε)/3) |
| Theorem 3 · second_tradeoff | [0,1/4] | (16+48R) n^(1+ε) | (132L+562) n^((2−5ε)/3) |

Each output serves every vertex pair. The spanners are subgraphs. Emulator edges carry finite input distances. Extended natural distances include disconnected pairs. The [expanded contracts](scripts/Contracts.lean) check the graph types, weight sum and both distance inequalities. The explicit finite inequalities give the stated asymptotic rates.

There is also a [proof for the printed first construction](SparseV1/Consequences.lean#L11) with at most 14 n^(1+ε) edges and error 4(18L+6) n^((1−ε)/2). It uses the original clustering and strip rules with a repaired argument for Claim 3.

## What changed in the proofs

- [Choice](SparseV1/Choice.lean) constructs consistent paths on every graph. [Original](SparseV1/Original.lean) and [Printed](SparseV1/Printed.lean) treat the source clustering, strip history, edge count and first algorithm.
- [Failure](SparseV1/Failure.lean) refutes the direct-intersection premise as a route guarantee. A legal triangular ladder defeats Lemma 2 and Claim 5 for both continuations with the usual empty-demand convention. The loss is unbounded relative to every proposed polylogarithmic allowance. [LocalRepair](SparseV1/LocalRepair.lean) gives a sufficient replacement.
- [Remainder](SparseV1/Remainder.lean) refutes unrestricted Lemma 3 for distinct endpoints on arbitrarily large graphs. The repaired statement counts complete blocks and explicitly bounds the remainder.
- [Greedy](SparseV1/Greedy.lean) proves the deterministic incidence-scan bound and a separate random sampling estimate. [Demands](SparseV1/Demands.lean) and [Size](SparseV1/Size.lean) verify the printed demand-size and terminal calculations. The printed sourcewise continuation uses an explicit edge-budget interface to citation [12]. The actual existence proof supplies its own terminal-pair graph in [SubsetPlusTwoFold](SparseV1/SubsetPlusTwoFold.lean).
- The revised construction uses [charged strip purchases](SparseV1/Strip.lean), [zones around segments](SparseV1/Zone.lean), [ordered access to terminals](SparseV1/Bridge.lean) and [the two output graphs](SparseV1/Final.lean). These proofs preserve all three theorem strengths.

## Reproduction

This folder is a standalone Lake package. Its toolchain and nine dependency pins match the base repository. From this directory with the pinned Lean release, Git and Python 3 available, run the following commands.

```bash
sha256sum -c SHA256SUMS
./verify.sh
```

The first build needs access to the pinned packages and the mathlib cache, or their existing local copies. The full script checks the package revisions and tracked diffs, scans project sources, builds with warnings fatal, recursively audits axioms, replays the root in a fresh Lean kernel, replays each defining module, checks expanded contracts and runs separate graph challenges. The development command `./verify.sh --quick` skips the revision checks, source scan and kernel replays.

[Verification records](docs/verification.md) distinguish the frozen starting point, the independent mathematical review and the two clean local builds. To regenerate the source map, run `python3 scripts/crosswalk.py`. The package includes no compiled objects, dependency trees or hosted application.
