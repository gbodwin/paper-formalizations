# A Note on Distance-Preserving Graph Sparsification

Greg Bodwin. Information Processing Letters (2022).
Source: https://arxiv.org/abs/2001.07741v3 (7 May 2021).

Selected on 11 October 2026 after checking all nine existing Sites, accessible
GitHub repositories, the full main tree, and all repository branches. No prior
Site or Lean project for this paper was found.

## Verified results

[Independent review](https://github.com/gbodwin/paper-formalizations/blob/fef362eb61485e6f7d46d2ef3fab2f834c12c9ed/checkpoints/combined-integration-20261016/INDEPENDENT_ACCEPTANCE.md#L53-L80)
accepted the Main Lemma and all five principal bounds under the documented
[finite graph assumptions](PROOF_COVERAGE.md#L16-L36) at
`34bda2f53bb8bd31cb7fb8322bf1499dc002d459`.
[Combined CI passed](https://github.com/gbodwin/paper-formalizations/actions/runs/38839172392)
using a [separate trigger](https://github.com/gbodwin/paper-formalizations/blob/9d6411e936844a597a1dd2c87f2bd9c04d879c57/.github/workflows/conditional-plus6.yml#L21-L24).
This acceptance supersedes the earlier +2 milestone and the pending status in
the frozen coverage map. The [updated correction notes](https://github.com/gbodwin/paper-formalizations/blob/fef362eb61485e6f7d46d2ef3fab2f834c12c9ed/A%20Note%20on%20Distance-Preserving%20Graph%20Sparsification/CORRECTIONS.md)
retain the Theorem 12 triangle inequality repair, the Theorem 5.2
reachability correction and the withdrawal of the earlier all-pairs +4 claim.

## Finite sampling supplement

The [reviewed supplement](supplement/REVIEW.md) proves the one- and two-set
hit probabilities, the first and second moments of the sample size and the
expected edge costs in Theorems 4, 5.1, 8, 11 and 12. It uses independent
vertex inclusion, including for Theorem 11. Its inputs are deterministic
neighborhood sizes and per-sample purchase budgets. The correspondence to
the graph proofs was checked mathematically. The graph proofs use their
original deterministic constructions. No runtime guarantee is claimed.

[Probability identities](supplement/Bernoulli.lean) ·
[Edge budgets](supplement/SamplingCosts.lean) ·
[Source rates and Theorem 12](supplement/SourceRates.lean) ·
[Applications and boundary cases](supplement/SourceApplications.lean)

With the pinned dependencies installed, run the following from the repository
root. The final command replays all four modules and their imports in a fresh
kernel environment.

```sh
set -eu
p="A Note on Distance-Preserving Graph Sparsification/supplement"
(cd "$p" && sha256sum -c sources.sha256 && python3 check_small.py)
tmp=$(mktemp -d)
bash "$p/verify.sh" "$tmp"
cd "$tmp"/sampling.*
LEAN_PATH="$(cat search-path.txt)" leanchecker -v --fresh SourceApplications
```

## Historical certified milestone

Commit `2c4f35bc73c7787945a0f781ba06164d75fbfaee` passed compilation,
the declaration-wide axiom audit (87 declarations), and separate official
Lean kernel replay:
https://github.com/gbodwin/paper-formalizations/actions/runs/38144314809

This milestone proves the main amplification lemma, the graph neighborhood
lemma, and an actual +2 slack construction with explicit integer cost bounds.
It also proves a finite weighted-expectation witness lemma and an actual graph
counterexample to a printed equality. The complete +2 theorem is certified, including disconnected graphs and empty demand sets. This is not yet a certification of all five graph applications.
See `PROOF_COVERAGE.md` for statement-level scope and `CORRECTIONS.md` for repairs.

## Reproduce the original graph checks

Use the root repository's pinned Lean 4.34.0 and mathlib revision.

```sh
lake build SlackSparsification
lake env lean 'A Note on Distance-Preserving Graph Sparsification/verification/Audit.lean'
for file in 'A Note on Distance-Preserving Graph Sparsification/SlackSparsification/'*.lean; do
  module="SlackSparsification.$(basename "$file" .lean)"
  lake env leanchecker -v "$module"
done
```

The audit permits only `propext`, `Classical.choice`, and `Quot.sound`.
There are no proof holes, new axioms, or `native_decide` certificates.
The supplied finite witnesses use ordinary kernel-checked proofs.
The repository-wide module index, axiom audit and kernel script include this library.

The local container denies the Lean runtime's per-process executable lookup.
Unmodified GitHub Actions provides the compiler and checker; no kernel or
runtime patch is used. Checkpoint commits are preserved even when a new draft
fails; always use the exact certified commit above for a verified release.

## Source and reading edition

`source/extremallog.tex` and `source/extremallog.bbl` preserve arXiv v3.
`source/corrected-reading.tex` applies the explicitly marked C1 and C6 repairs.
The author already retracted the earlier all-pairs +4 claim in v3; this is not
presented as a new finding.
