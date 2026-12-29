# Multi-level Weighted Additive Spanners

[Lean formalization] · [Ahmed et al., arXiv:2102.05831v3](https://arxiv.org/pdf/2102.05831v3) · Lean 4.34.0

[Statement and proof crosswalk](approved/CROSSWALK.md) · [Theorem 5 proof and running time](approved/THEOREM5.md) · [Exact reviewed ZIP](MLWAS-2102.05831v3-Lean-private-approved-20261229.zip)

**Theorem 5** retains the original Õ(n/√|S₁|) approximation and additive
allowance +2W for positive integer edge weights in [1,W] with W = O(log n).
The [alternate Las Vegas proof](extensions/Approved.lean) permits arbitrary
finite nested levels, repeated sets and disconnected inputs. It trims
trivial levels and preserves zero optimum. Lean verifies accepted outputs,
vanishing survival probabilities and bounded expected sampling work.
The expected polynomial bit-time implementation is justified in the
written proof. This result makes no worst-case random-stream guarantee
and gives no unrestricted positive-real extension of Theorem 5.

## Reading the proofs

- [Section 2](extensions/ExactSkip.lean) skips already-covered pairs
  while retaining the original threshold and purchase comparison.
  [Corollaries 2 and 7](extensions/Consequences.lean) use this solver.
  The pairwise construction uses the verified amplified sampling variant.
- [Theorem 4](base/MLWAS/Levels.lean) retains the exact single-level oracle
  assumption. [Theorem 6](base/MLWAS/Decay.lean) supplies the bound under
  the stated decay assumptions.
- [Section 5](extensions/Purge.lean) extracts a simple path from each
  feasible binary support, which can also contain cycles.
  [Path optimality](extensions/Integrated.lean) preserves the objective
  without adding constraints.
- [Figure 1](approved/Figure1.svg) is schematic. Its [edge counts](extensions/FigureOne.lean)
  give **9 + 48 = 57 > 12 + 40 = 52**. No feasibility or optimality
  claim is made for an unspecified input. The [separate obstruction](extensions/Caption.lean)
  explains the limits of the original labels.

**Historical experiments remain unreproduced.** The archived inputs and
outcome records are incomplete. The mathematical checks certify no historical
solver outcomes, timings, plotted trends or empirical ratios. See the
[crosswalk](approved/CROSSWALK.md) for the data discrepancies and the
precise status of the algorithms and external citations.

## Verification

The exact ZIP retains its original filename, prepublication labels and
historical snapshots for byte-for-byte verification. Its approved SHA-256 is
`1dbba38e3adaad9ea9016b9ba4df8b2ef003e7dfbb2cb9ff89977e1109fe85a2`.
The [approved ledger](approved/CROSSWALK.md) supersedes older status notes
in the embedded archives. The [base](base/) and [extensions](extensions/)
expose the original proof sources for browsing.

Run from this paper directory on Linux with Python 3 and assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 -B check.py
```

For the full local replay, first install the toolchain specified in
[base/lean-toolchain](base/lean-toolchain). With the matching Lean,
leanchecker and Lake on PATH, run the following.

```sh
(cd base && lake exe cache get)
ELAN_TOOLCHAIN="$(cat base/lean-toolchain)" python3 -B check.py --proof
```

The verifier checks the 133 browsable Lean files against the reviewed
archive and runs the release gate. The proof option also builds the base,
runs the strict proof checks and separate kernel replays, then executes
the finite tests. The recursive axiom policy permits only `propext`,
`Classical.choice` and `Quot.sound`. The main replay covers 2,444 logical
roots and 21,995 constants. The separate figure replay covers 36 roots
and 8,520 constants, with overlap. The repository's root CI checks its
own listed libraries. The commands above verify this standalone paper.
