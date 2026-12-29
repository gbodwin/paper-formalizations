# Verification record for arXiv 1812.05778v2

This private worktree starts at [943cad9 on vft-complete-20261010](https://github.com/gbodwin/paper-formalizations/tree/943cad9af50ae3b05d6c1728e0f0447141d5069c). Its 21 proof modules match proof commit `e169e38a7e68b5aa552c278dfbd8a7d6eb06e06e`. Public main at `7bacf7871a0dddd88d72e1ab50a219967e9464f4` and the initial checkout at `dc376e8efac8c1bc236abbe68d296060d7ba4142` had identical 13-module VFT trees. The saved Bodwin-VFT-End-to-End.patch also describes the earlier VFT stage.

The [source review](../SourceReview.md) separates the two literal obstructions from the verified finite theorems. The [CI record](ci-result.json) refers only to the recovered proof commit.

## Local checks

- Lean 4.34.0 at `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` and mathlib at `5ed2965256430c3649e86755f9576b54eca72435`. Lake used the original manifest. Only this paper was rebuilt.
- The [recovered run](recovered.log) passed its audit of 308 declarations. Four warnings concerned automatically included section variables. The four declarations now specify the same instance parameters explicitly, leaving the proof bodies unchanged.
- The [signature comparison](signatures.log) retained 146 prior named theorem types. Use [Signatures.lean](Signatures.lean) via `lake env lean` in both built trees and pass the two outputs to [signatures.py](signatures.py) in old/new order. The comparison uses kernel type expressions for non-internal theorem names in VFTSpanners, ignoring generated hygiene indices and renamings of universe variables. There are 170 such names after the extension.
- [Lake build](build.log) and [strict replay](strict.log) passed. The script checks the exact module index and scans sources for proof holes and unsafe declarations. It removes project output from the search path, compiles all 27 modules and the root into an empty directory with automatic implicits disabled and warnings fatal, then replays proof modules sequentially and the root prefix collectively.
- The [recursive audit](audit.log) uses `Lean.collectAxioms` for each declaration identified by defining module, including private and generated declarations. All 368 passed with only `propext`, `Classical.choice` and `Quot.sound` permitted.
- [Executable smoke checks](smoke.log) cover an empty universe, zero and excess faults, oracle results and all nine budgets from zero to eight for eight labels.

## Independent review

A separate skeptical auditor reviewed Cartesian, Ceiling, ExactLimitation, Exhaustive, Rounding and TieOrders against the source and [reference 9](https://arxiv.org/pdf/1710.03164#page=9), and inspected the strict replay, recursive audit and finite tests. The reviewer found no mathematical defect within the documented scope. The review emphasized surviving query endpoints, the per-edge eligible fault universe, and the distinction between arbitrary high girth for blocking and extremality for density. Those qualifications are in the source review.

[finite_review.py](finite_review.py) uses Python standard-library combinatorics and exact rational arithmetic independently of Lean. The [run](finite.log) checks 11,100 ceiling-sample probabilities, rounded parameters through n = 300 and 23,486 ordered weighted greedy runs on four vertices. These cover all edge sequences without repeats, every sorted split between zero and unit weights, both fault models, stretch three and budget one. Distances use Floyd–Warshall.

The cycle check covers every labelled base graph on one through five vertices with one through three copies per vertex. It enumerates undirected simple cycles of length at most six strictly below the base girth. All 191,731 such cycles across 3,297 blow-ups contained a pair.

## Proof identity and final replay

The reviewed local proof commit is `3c7ad05e108c5adc8956cc234bfb50692942398a`. Its VFTSpanners proof directory has Git tree ID `a629a3ea9a1e775d0677ef72ce82e0bb1d3963be`. The [fresh kernel replay](kernel-fresh.log) passed for the root with all imported declarations, using `LEAN_NUM_THREADS=2 lake env leanchecker -v --fresh VFTSpanners`. A second [clean extraction and rebuild](archive-test.log) of the focused source archive passed with the same 368-declaration recursive audit. This final evidence update changes only the verification record and logs.
