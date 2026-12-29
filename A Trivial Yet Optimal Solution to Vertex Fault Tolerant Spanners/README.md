# A Trivial Yet Optimal Solution to Vertex Fault Tolerant Spanners

Greg Bodwin and Shyamal Patel · [arXiv 1812.05778v2](https://arxiv.org/abs/1812.05778v2)

**Private verification checkpoint** · [Source review, obstructions and diagrams](SourceReview.md) · [Replay evidence](verification/Checkpoint.md)

The finite VFT and EFT theorems retain the recovered rounding convention.
Two literal readings of the paper fail. The diagrams and Lean counterexamples
in the source review explain exactly which claims are verified.

- [Every allowed tie order](VFTSpanners/TieOrders.lean) for Theorem 1 and Corollary 2.
- [Lemma 4 with the paper's ceiling](VFTSpanners/Ceiling.lean).
- [Every vertex count](VFTSpanners/ExactLimitation.lean) and [dense budgets](VFTSpanners/Rounding.lean).
- [Cartesian product obstruction and exact blow-up pairs](VFTSpanners/Cartesian.lean).
- [Executable exhaustive query enumeration](VFTSpanners/Exhaustive.lean).

## Recovered results

- [Main theorem](VFTSpanners/PaperTheorem.lean): `VFTSpanners.vft_greedy_theorem_one`.
- [Corollary 2](VFTSpanners/Corollary.lean): `VFTSpanners.corollary_two`.
- [EFT main theorem and corollary](VFTSpanners/EdgeMain.lean):
  `eft_greedy_theorem_one`, `eft_corollary_two`.
- [Real-exponent corollaries](VFTSpanners/RealBounds.lean), with uniform constant 72.
- [Final edge-blocking limitation](VFTSpanners/EdgeLimitation.lean).
- [Naive exhaustive query counts](VFTSpanners/Runtime.lean).
- [All proof modules](VFTSpanners/), imported by [VFTSpanners.lean](VFTSpanners.lean).
- [Statement map and scope boundaries](../docs/statement-map.md).
- [Verification record](../docs/verification.md).

## Reproduce from the repository root

Use the pinned Lean toolchain and Lake manifest. The cache command below
fetches only dependencies imported by this paper.

```sh
D="A Trivial Yet Optimal Solution to Vertex Fault Tolerant Spanners"
lake exe cache get $(grep -h '^import Mathlib' "$D"/VFTSpanners/*.lean | cut -d' ' -f2 | sort -u)
lake build VFTSpanners
LEAN_NUM_THREADS=2 lake env python3 "$D"/verification/replay.py
LEAN_NUM_THREADS=2 lake env leanchecker -v --fresh VFTSpanners
python3 "$D"/verification/finite_review.py
```

The other papers in the shared repository are outside this replay.
