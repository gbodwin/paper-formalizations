# Notes on the Linear Algebraic View of Regularity Lemmas

Lean formalization of the thirteen numbered results in Greg Bodwin and Tuong Le, [arXiv 2505.18740v2](https://arxiv.org/pdf/2505.18740v2). The [statement map](MAP.md) gives the precise bounds and hypotheses. The [proof guide](PROOFS.md) explains the arguments, and the [elaborated statements](evidence/statements.txt) show the definitions and theorem types.

| Result | Main proofs |
| --- | --- |
| 1–3 · Low-rank approximation | [Matrix](Notes/Matrix.lean), [Spectral](Spectral.lean) |
| 4–6 · Cutrank approximation | [Matrix](Notes/Matrix.lean), [Rectangles](Rectangles.lean), [Fidelity](Fidelity.lean) |
| 7 · Weak regularity for graphs | [Partition](Notes/Partition.lean) |
| 8–10 · Discrepancy and irregular pairs | [Discrepancy](Notes/Discrepancy.lean), [Regularity](Notes/Regularity.lean) |
| 11 · Equal parts and an exceptional set | [Equal](Notes/Equal.lean), [strict strengthening](Endpoints.lean) |
| 12 · Arbitrary atoms in a real inner product space | [Matrix](Notes/Matrix.lean), [Core](Notes/Core.lean) |
| 13 · Graphons | [Graphon](Notes/Graphon.lean), [Attainment](Notes/Attainment.lean), [Completion](Completion.lean) |

## Scope

Theorem 5 uses positive k. At zero its strict upper bound would require negative cutrank. The strict conclusions in 7, 10 and 11 require a nonempty graph. The strong approximation proof uses scheduled budgets for arbitrary growth functions. The [actual-rank stopping argument](Endpoints.lean) for Theorem 3 uses monotonicity. The existence result for Theorem 6 does not imply that every choice sequence of the printed algorithm obeys the scheduled bound.

In §4.2 the normalized one-rectangle score is the absolute sum divided by the square root of the area, with zero assigned to empty sides. [CutReview.greatest](Rectangles.lean) proves the norm identity for real matrices. The exact polynomial-time computation claim applies to **entrywise nonnegative rational matrices, including zeros**, as in [Theorem 19 of the cited paper](https://arxiv.org/pdf/1911.11868v5#page=19). This restriction concerns computation only. The approximation statements are unchanged. The polynomial-time algorithm is cited background. The [selector interface](Selector.lean) requires its guarantee on every rational residual, which may be signed even when the input is nonnegative. The exhaustive routines and conditional reductions here do not certify polynomial running time on those residuals.

## Reproduce the checks

Use the Lean 4.34.0 toolchain selected by `lean-toolchain`, with `leanchecker`, Git, Bash, GNU coreutils and Python 3.10 or later. From this directory run

```bash
sha256sum -c SHA256SUMS
bash setup.sh
python3 verify.py
```

Setup fetches the pinned dependencies and Mathlib cache. The verifier compiles 55 library modules and six standalone programs in a fresh output directory with automatic implicit arguments disabled and warnings treated as errors. The [import root](ReviewRoot.lean) and [axiom audit](ReviewAudit.lean) check the 55 library modules together, permitting only `propext`, `Classical.choice` and `Quot.sound`. The verifier also runs the 16 [inspection drivers](checks), compares the statement dumps and replays the 61 compiled modules with the Lean kernel. The standalone programs have distinct entry points and are checked separately. The repository's root CI has a separate, fixed target list.

See the [MIT license](LICENSE) and the [Apache 2.0 license](Apache-2.0.txt) for the attributed adaptation in [Selection](Notes/Selection.lean).
