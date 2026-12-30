# Bridge Girth

Lean 4 formalization and proof notes for [*Bridge Girth: A Unifying Notion in Network Design*](https://arxiv.org/abs/2212.11944v4) by Greg Bodwin, Gary Hoppenworth and Ohad Trabelsi.

Start with the [source crosswalk](CROSSWALK.md). It links 83 numbered results, 33 definitions, nine figures and three tables to the exact v4 pages and identifies the proof or assumption for each. Read the [statement corrections](CORRECTIONS.md) before applying a theorem. In particular, bridge avoidance is closed under all allowed subsystem moves, with the size and budgets measured on the starting system.

## Proof guide

| Topic | Lean entry points | Supporting notes |
|---|---|---|
| Girth, regularization and finite bounds | [FiniteReach](Proofs/FiniteReach.lean), [SamplingFinal](Proofs/SamplingFinal.lean) | [Assembly](ASSEMBLY.md), [source deductions](SOURCE.md), [binary cut](BINARY.md) |
| Reachability, exact distances and hopsets | [OffUpper](Proofs/OffUpper.lean), [StrongCore](Proofs/StrongCore.lean), [DPUniform](Proofs/DPUniform.lean), [OriginPolicy](Proofs/OriginPolicy.lean) | [Corrections](CORRECTIONS.md) |
| Weighted oracles and approximate distances | [WeightedFinal](Proofs/WeightedFinal.lean), [EndpointTransfer](Proofs/EndpointTransfer.lean), [Matching51](Proofs/Matching51.lean) | [Domains](FEASIBILITY.md) |
| Cuts, flows and directed Steiner forest | [ApprovedInputs](Proofs/ApprovedInputs.lean), [ProductFinal](Proofs/ProductFinal.lean), [LPFactor](Proofs/LPFactor.lean), [PathsGap](Proofs/PathsGap.lean) | [Construction details](DETAILS.md) |

The Lean declarations give the exact hypotheses and conclusions checked by the kernel. The notes explain translations between source objects and their Lean representations, asymptotic deductions and replacements for intermediate arguments. Cited estimates remain explicit inputs where used. Conjecture 9 remains open. Theorem 31 uses the stated uniform ordered-cycle conjecture on the diagonal. Theorem 51 proves implications whose global comparison premise already fails at stretch two. No conclusion for the original unrestricted ordinary infinite test follows merely from the corrected offline comparison.

## Reproduce the verification

Use Python 3.9 or later and the [pinned Lean distribution](lean-toolchain), including leanchecker. No Mathlib download is needed. From the repository root run

```sh
cd 'Bridge Girth'
sha256sum --check --strict SHA256SUMS
python3 -B verify.py
```

[verify.py](verify.py) copies the sources into a new temporary directory, compiles each module and [Paper.lean](Paper.lean) with implicit variable creation disabled and warnings treated as errors, runs [Audit.lean](Audit.lean), and invokes `leanchecker --fresh -v Paper`. The audit collects axiom dependencies recursively for every declaration of the listed proof modules. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The checks cover the formal statements. The crosswalk distinguishes arguments in the notes and external premises from Lean proofs.
