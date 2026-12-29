# A Trivial Yet Optimal Solution to Vertex Fault Tolerant Spanners

Greg Bodwin and Shyamal Patel · [arXiv 1812.05778v2](https://arxiv.org/abs/1812.05778v2)

**Private release** · [Approved correction ledger](Corrections.md) · [Source review, obstructions and diagrams](SourceReview.md) · [Verification history](verification/Checkpoint.md)

Greg Bodwin approved the independent blow-up on p. 3 and the argument
max{2, ⌊n/f⌋} in Theorem 1. The two fault models and Corollary 2 use the
original weighted algorithm. The ledger links each correction to its proof
and to a counterexample to the literal wording.

- [Every allowed tie order](VFTSpanners/TieOrders.lean) for Theorem 1 and Corollary 2.
- [Lemma 4 with the paper's ceiling](VFTSpanners/Ceiling.lean).
- [Every vertex count](VFTSpanners/ExactLimitation.lean) and [dense budgets](VFTSpanners/Rounding.lean).
- [Cartesian product obstruction and exact blow-up pairs](VFTSpanners/Cartesian.lean).
- [Executable exhaustive query enumeration](VFTSpanners/Exhaustive.lean).

## Main declarations

- [Main theorem](VFTSpanners/PaperTheorem.lean): `VFTSpanners.vft_greedy_theorem_one`.
- [Corollary 2](VFTSpanners/Corollary.lean): `VFTSpanners.corollary_two`.
- [EFT main theorem and corollary](VFTSpanners/EdgeMain.lean):
  `eft_greedy_theorem_one`, `eft_corollary_two`.
- [Real-exponent corollaries](VFTSpanners/RealBounds.lean), with uniform constant 72.
- [Final edge-blocking limitation](VFTSpanners/EdgeLimitation.lean).
- [Naive exhaustive query counts](VFTSpanners/Runtime.lean).
- [All proof modules](VFTSpanners/), imported by [VFTSpanners.lean](VFTSpanners.lean).
- [Statement map and scope boundaries](../docs/statement-map.md).
- [Earlier verification records](../docs/verification.md).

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
