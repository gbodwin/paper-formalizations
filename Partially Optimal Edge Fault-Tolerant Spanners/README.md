# Partially Optimal Edge Fault-Tolerant Spanners

Lean 4 formalization of [arXiv 2102.11360v1](https://arxiv.org/pdf/2102.11360v1) by Greg Bodwin, Michael Dinitz and Caleb Robelle. Open the [root module](PartialEFT.lean) or [proof sources](PartialEFT/). The matching repository commit for the workflow and dependency pins is dc376e8efac8c1bc236abbe68d296060d7ba4142.

## Verified scope

The formalization covers the internal results of this version under the [documented corrections](Author.md). Theorems 1.1–1.3 report prior results. The additional linear lower bound is proved here. Conjecture 1.5 remains open. The structural observation is a conditional implication.

The [strict receipt](verification/final.log) records 76 proof modules plus the aggregate, 2,040 declarations, and fresh kernel replay. The [source ledger](Ledger.md), [claim index](verification/crosswalk.json), [review](Review.md) and [release record](verification/release.json) document the checks. The independent mathematical review was conducted by another Codex reviewer. It was separate from Lean execution and finite tests.

## Main results

Start with [Author.md](Author.md) for the approved v1 corrections and [Graph.both_split](PartialEFT/AuthorRoute.lean) for the complete proof via equitable splitting and direct expectation at p = 8k/d. The alternative [Graph.both](PartialEFT/Exponents.lean) keeps all original vertices during counting and uses one-color sampling. Both routes preserve f, stretch and the two asymptotic edge bounds. The natural domain for Theorem 2.1 is 2 ≤ N and 1 ≤ f ≤ N with N ≤ (Cf)¹¹ for fixed positive C.

Lean proves both upper bounds and the supporting counting results. The efficient scan has a degree-six work bound in an explicit comparison model. The constructed family proves the k = 7 lower bound with the repaired B.2 polygon convention. For 2 ≤ N ≤ f⁴ the lower bound needs no geometry. The stronger exact-order theorem uses the actual spacing of the Ree–Tits family. The leading lower term holds through f = O(N²), and both terms hold through f = O(N). These upper limits are necessary for uniform bounds. The source pin is a digest of the numbered PDF reader extraction.

The field construction, both stabilizer factorizations and all required incidence rules hold for every odd binary extension degree. Lean proves the corrected B.2 existence statement with constant 8. The new exact-order result covers every N ≥ 2 and f ≥ 1 with N ≤ (Cf)¹¹ for fixed C, capping the two terms separately at quadratic edge scale.

The [final source ledger](Ledger.md) also covers the unnumbered structural implication and the two descriptions of the exact scan. For k = 7 the proposed structural estimate would imply the girth conjecture at that parameter. The estimate itself remains hypothetical.

## What to open

* [Scope.md](Scope.md) distinguishes the two lower-bound statements, the upper limits on budgets and the exact quantifiers. [Sharp.lean](PartialEFT/Sharp.lean) proves sufficiency and necessity.

* [Return.md](Return.md) explains the symbolic certificate, the closed pencil of lines, the two stabilizer identities and the resulting global family. The entry points are [OctagonFamily.lean](PartialEFT/OctagonFamily.lean) and [Unconditional.lean](PartialEFT/Unconditional.lean).

* [Filtration.md](Filtration.md) gives the global distance formula and its hypotheses.

* [Algebra.md](Algebra.md) gives the coordinate conventions, proof of transitivity on the local directions, independent tests and a counterexample to relying on transitivity alone.

* [Geometry.md](Geometry.md) describes the geometric input, counts and girth, the exact-size refinement and the checked finite example.

* [Repairs.md](Repairs.md) lists eight corrections, conventions and scope notes.
* [PartialEFT/Exponents.lean](PartialEFT/Exponents.lean) proves both upper bounds in one theorem. [PartialEFT/Costed.lean](PartialEFT/Costed.lean) includes the executable natural-weight implementation and its guarantees.
* [PartialEFT/Normalize.lean](PartialEFT/Normalize.lean) derives the scaled input from B.2 at the original point count. [PartialEFT/Budget.lean](PartialEFT/Budget.lean) treats budgets prescribed as monotone functions of the final number of vertices.
* [Map.md](Map.md) identifies the statements and corresponding declarations.
* [Review.md](Review.md) records the mathematical checks, repairs and remaining limitations.
* [source.json](source.json) pins the complete versioned PDF reader extraction. The SHA-256 is for that extraction. The Cloud network declined access to raw PDF bytes. No PDF digest or TeX archive is claimed.
* [verification/final.log](verification/final.log) records strict compilation, the recursive dependency audit, fresh kernel replay and independent distance comparisons.
* [PartialEFT/Main.lean](PartialEFT/Main.lean) removes the sorted-weight assumption using a constructed linear order. [PartialEFT/Checks.lean](PartialEFT/Checks.lean) does the same for the executable modified scan.
* [PartialEFT/Joint.lean](PartialEFT/Joint.lean) proves both incidence-count bounds and combines the two spanner lower terms on one graph.
* [PartialEFT/Lower.lean](PartialEFT/Lower.lean) proves the reduction from scaled geometry data. The theorem ree_tits now supplies that argument. There is no dependence on a girth conjecture.

## Reproducing the checks

From the repository root, use the pinned Lean 4.34.0 toolchain and the explicit PartialEFT target. The repository’s inherited workflow checks other default libraries. The paper-specific verification below is recorded separately.

```sh
sha256sum -c "Partially Optimal Edge Fault-Tolerant Spanners/SHA256SUMS"
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Basic.ENNReal.Inv Mathlib.Basic.ENNReal.Operations Mathlib.Data.Finset.Max Mathlib.Data.Finset.Sort Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sum Mathlib.Data.Nat.Sqrt Mathlib.Data.Prod.Lex Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.FieldTheory.Finite.GaloisField Mathlib.Tactic.FieldSimp
lake build PartialEFT
lake env python3 "Partially Optimal Edge Fault-Tolerant Spanners/verify.py"
```

The verification script creates a fresh project output directory, excludes the existing project's olean directory, recompiles in dependency order with warnings as errors and autoImplicit disabled, and checks source hashes before and after. It audits every imported declaration defined in these modules, including generated declarations, using Lean.collectAxioms. The allowlist consists of propext, Classical.choice and Quot.sound. The independent [dependency harness](verification/Dependencies.lean) follows project-local type and proof references. Both inspection harnesses run outside the proof modules. The root imports every project module. Lean's leanchecker --fresh replays the exact root and all transitive imports into an empty kernel environment. This reuses the official Lean kernel implementation. It is separate from the semantic argument that a theorem matches the paper.

The smoke test runs the compiled Lean algorithm. A separate Python checker reconstructs graphs from the outputs and independently computes the distances. See [crosscheck.py](crosscheck.py). Neither the tests nor the audit harness are imported by the main proof.


[MeterSmoke.lean](MeterSmoke.lean) tests the weighted list implementation on unsorted input with repeats. [metercheck.py](metercheck.py) simulates the counter and edge choices with loops and independently checks fault distances. [verification/Statements.log](verification/Statements.log) prints theorem signatures and definitions. To reproduce the supplementary checks, run the following from the archive root after the build.

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true "Partially Optimal Edge Fault-Tolerant Spanners/verification/Statements.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "Partially Optimal Edge Fault-Tolerant Spanners/verification/Dependencies.lean"
cd "Partially Optimal Edge Fault-Tolerant Spanners"
python3 verification/finite.py
python3 verification/bypass.py
python3 verification/fidelity.py
python3 metercheck.py verification/meter.txt
python3 verification/binary_octagon.py
python3 verification/check_octagon.py
python3 verification/field_panels.py
python3 verification/exact_sizes.py
python3 verification/sharp_test.py
python3 verification/overview_test.py
python3 verification/author_test.py
python3 verification/panel_test.py
python3 verification/flag_test.py
python3 verification/closure_control.py
python3 verification/filtration_test.py
python3 verification/return_test.py
python3 -B verification/cubic_test.py
python3 -B verification/derive.py
python3 verification/crosswalk.py | cmp - verification/crosswalk.json
```

The tests cubic_test.py and derive.py independently check the substitutions and recover the auxiliary tables. The kernel checks the entire fixed certificate during compilation and again during replay. Allow several additional minutes for this reduction.

The optional return_test.py check retains about 4.7 million distinct projective flags. Allow about 2 GB of free memory for this test. It is independent of the Lean proof.

To regenerate the test data, pass a new output filename to verification/panel_test.py or verification/filtration_test.py. Compare the results with verification/panel_oracle.json or verification/filtration_oracle.json respectively.

The archived Lean build uses only the pinned official dependencies. The proof targets do not import the checks under verification/.

The [reader coverage report](verification/source_coverage.log) checks the digest, contiguous line numbering and all 28 numbered headings. To reproduce this index check with a matching numbered reader extraction, run python3 verification/source_coverage.py followed by its path from the paper directory. See [Author.md](Author.md) for the distinction between checked statements and explanatory readings.
