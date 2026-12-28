# Restorable Shortest Path Tiebreaking for Edge-Faulty Graphs

Greg Bodwin and Merav Parter · [arXiv 2102.10174v4](https://arxiv.org/pdf/2102.10174v4) · Lean 4.34.0

The central [Theorem 2](RestorableShortestPaths/Core.lean#L159) selects one consistent shortest path per reachable ordered pair. After a single edge failure, two selected outgoing paths that avoid the failure suffice for each surviving pair. Reverse the second path at the meeting point.

[Statement register](RestorableShortestPaths/SCOPE.md) · [Approved corrections and proof changes](RestorableShortestPaths/CORRECTIONS.md) · [Per-item audit](audit/register-report.json) · [Interface evidence](audit/interface/interface-report.json)

## Reading the result

The baseline is the 27-page v4 PDF. Its [index](audit/paper-index.json) records the viewer extraction hash. The original PDF byte hash was unavailable. The register maps 38 numbered items plus Observation 1. Algorithm 1 is treated with Theorems 3 and 29. Nine entries are definitions. Several statements recur in different sections.

**Theorem 35 is an external citation.** Ghaffari's general scheduling theorem receives no Lean proof credit. The checked bounded scheduler and the specialized source-job application in Lemma 36 use the assumptions in the correction log. The archived declaration named `Schedule.theorem35` is the bounded implementation.

The register and correction log are the frozen records at `fe304193502dc1d45026b94272d62903df22424d`. The 233 library modules are byte-identical to `9fb7f8b143836e8f7e89c703630bfef21093c050`. This directory supplies its own Lake target, leaving the parent repository's configuration alone. The dependency manifest and toolchain are unchanged. The external checks live in [supplement](supplement). None of the original results imports that directory.

| Items | Scope that matters for the verification |
| --- | --- |
| 3, 29, Algorithm 1 | Compact defaults and exceptions. The fully materialized table carries its own cost. |
| 8 and 9 | Startup and transmission proofs use the same finite-port model. See the added interface check below. Expected spanner sizes and high-probability sizes remain distinct. |
| 11 | Distinct surviving endpoints, plus a separate empty path for the diagonal. |
| 21–23 | Nonempty unsigned families with distinct incidence vectors for 21. Signed isolation over at most n²(m+1)ᶠ trials for 22, preserving the claimed bit and probability bounds. The deterministic construction in 23 has its own bit bound. |
| 27 | The theorem and bound are unchanged. The approved construction uses leaf-only bridges even for one source. It omits the printed shortcut from the final spine vertex and adds a fixed global tie rule. |
| 32, 34, 36 | Positive fault budget and 1 ≤ σ ≤ n for 32. Bounded common-scale fixed-point weights for 34 and the specialized scheduling application. |
| Observation 1, 38 | Positive exact integral square-root chains. Depth is f at d=1 and at most 2d for d≥2. Vertex count is bounded above by 2fd². The corrected suffix in 38(2) includes later copies and the inclusive tail of the current copy. |

[CheckCount](supplement/CheckCount.lean), [PathCount](supplement/PathCount.lean), [Depth](supplement/Depth.lean), [ReadDepth](supplement/ReadDepth.lean) and [LeafCover](supplement/LeafCover.lean) supply the independent Appendix B checks. The depth bound does not extend to arbitrary floor roots.

## Startup and packet execution

The historical register marks the link between startup and later phases as manually reviewed. This package adds [Interface.lean](supplement/Interface.lean) to check that precise link for Theorem 8(2,3) and Corollary 9(2,3).

* `StartupInterface.preserver` uses [Joined](supplement/Joined.lean) to obtain the election, source count, relabeling, port presentation, cost and correctness witnesses together. `spanner` uses the same learned naming interface and [SpannerBudget](supplement/SpannerBudget.lean) without requiring a nonempty center sample.
* `ports` recovers equality of dense port lists from the actual naming outputs. `sourceCount` derives the mapped cardinality and its bounds from a returned census.
* `physical₂`, `physical₃`, `additive₂` and `additive₃` pass those data to the [preserver](supplement/ReadTemporal.lean) and [spanner](supplement/ReadSpanner.lean) trace checks. At the same learned population and election stage, equal local observations and relevant local random draws suffice. Matching earlier incoming slots determines the next outgoing slot. Full incoming histories determine the indicated local decisions. The two executions may have different edge enumerations and edge counts.

The results are compositional. They retain the original startup algorithm and compare subsequent traces at the learned parameters. They do not assert a single instruction-level transition system for all election, startup and packet rounds. The one-fault case retains its original proof.

## Reproduce

Use a clean checkout, Linux x86-64, Git, Bash, Python 3.11+, sha256sum and the pinned Lean toolchain on PATH. From this directory, choose a fresh output location and run

```bash
bash replay.sh "$(mktemp -d)/receipts"
```

The script checks file hashes, requests the imported Mathlib cache, checks all nine pins, runs the strict library build and both module and fresh kernel replay, then compiles and replays the external modules in dependency order. It compares the 217 historical root signatures, direct references and axiom sets by matching their complete kernel readback digest. These are 208 theorem values, seven definitions and two structure signatures. It separately checks the eight interface theorem bodies, their signatures and dependency graph. The historical [register](audit/register-report.json) keeps its original classifications, including the two entries checked by phase.

The [receipt](audit/receipt.json) distinguishes the original build and separate client checks. The new interface audit checks all 18,713 reachable declarations against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. No unsafe or partial dependency was found. Lean's checker and elaborator share a kernel implementation. The client check adds no second-kernel claim.
