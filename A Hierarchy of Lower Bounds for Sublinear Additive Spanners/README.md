# A Hierarchy of Lower Bounds for Sublinear Additive Spanners

**Lean formalization of [arXiv 1607.07497v3](https://arxiv.org/abs/1607.07497v3)** by Amir Abboud, Greg Bodwin and Seth Pettie. The proofs use the original constructions, with the corrections, alternate arguments and precise ranges documented below. The index separates verified statements from external premises and discussion.

* [Statement index](A%20Hierarchy%20of%20Lower%20Bounds%20for%20Sublinear%20Additive%20Spanners/STATEMENTS.md) maps all 42 numbered items to proof modules, qualifications and source locations.
* [Scope and corrections](A%20Hierarchy%20of%20Lower%20Bounds%20for%20Sublinear%20Additive%20Spanners/SCOPE.md) states the exact base-case replacement and sampling law, and separates the conditional and unconditional claims.
* [Mathematical review](A%20Hierarchy%20of%20Lower%20Bounds%20for%20Sublinear%20Additive%20Spanners/REVIEW.md) records the source checks and qualifications.
* [Strict verification](verification.log) covers 333 mathematical modules, including import-only roots. The 282 earlier modules are unchanged. All 51 added modules have a second strict build with byte-identical module files. The new replay roots are Round21, Prescribed, Quant211, Truncate30, MixedSteiner, Remark29, Spheres54 and Cover57. The 25 recursive audits give 6,564 checks. A combined audit finds 6,563 distinct declarations in 330 nonempty modules. The generated equation Hierarchy.arc.eq_1 is checked separately in Sides56 and Hierarchy.StrictValue.

**Two corrections in Section 2.** In Lemma 2.2 read “at least on the order of” for the expected pair count. In Remark 2.9 take a same-terminal noncontracting emulator with nonnegative weights and expand only edges of weight at most f(d_K). All designated tests survive with at most 2m floor(f(d_K)) input edges. This preserves the original emulator lower bound without a diameter hypothesis. The separate Steiner-star observation concerns designated pairs only.

## Original construction

The original modular family now supplies the asymptotic spanner and oracle bounds in Section 2, the hopset tradeoff in Section 4 and the directed lower bound in Section 6. See Tower.sublinear, Tower.beta_lower, Ports.uniqueShortest, Radix.full46 and Cyl.full62. A size bound for any fixed smaller exponent holds at every sufficiently large order.

For Section 5, Ring56.full56 derives the corrected exact-girth base result. Tower.main53 and Tower.scales53 implement the original imbalanced construction through the final asymptotic substitution. The proofs assume the degree and girth premise High.Conjecture. Tower.fromBiclique, Tower.markedHost and Tower.replaceMatch establish the ordered-path and critical-edge invariants for the concrete constructions of Sections 2 and 5.

## Main changes

Theorems 3.1 and 3.6 use the cubic sampling range and small-accuracy range respectively. For 3.6 set Q=max(R,K), use (Q+4)^i joins, retain nearest forests, cap promotions and use sampling radius R for K≤R or 2K otherwise. Section 5 uses a separate balance, with no cubic assumption. For fixed K and γ the general emulator error bound is max{24γ·4^K,38Kγd^(1−1/K)}, with the second term sufficient when d≥16^K. Mixed accuracy is restricted to 0<ε≤1. Base513.balanced replaces 5.13 by the complete-or-incomplete lemma at the full downstream rates. Base513.cost proves the touched-cluster correction in Remark 5.14. Rates515.randomized proves a cost bound for the independent initial draws and conditional higher levels. Walk13.mixed is the separate unconditional existence theorem. No claim of standalone additive 2γ on all eligible center pairs is made.

Lemma 5.7 can first choose a covering subfamily with at most one witness per edge. This removes dependence on a separate upper bound on the number of candidate pairs. The corrected Lemmas 3.4, 3.5 and 5.6 use a maximum, a factor of two at scale two, and rounded disjoint sets for 1≤i≤γ. The vertex-count contradiction in 5.6 does not affect the conditional lower-bound proof. See the accuracy and fixed-depth qualifications in Scope.

## Rebuild and audit

Use Linux, Python 3.10 or later and the pinned Lean 4.34.0 toolchain. Mathlib is pinned at 5ed2965256430c3649e86755f9576b54eca72435. From this paper directory or a fresh archive extraction run

```sh
set -eu
sha256sum -c SHA256SUMS
paper="A Hierarchy of Lower Bounds for Sublinear Additive Spanners"
python3 -B "$paper/checks.py" | cmp - "$paper/checks.json"
python3 -B "$paper/review_checks.py"
python3 -B "$paper/original_checks.py"
python3 -B "$paper/ports_checks.py"
python3 -B "$paper/sequence_checks.py"
python3 -B "$paper/paths_checks.py"
python3 -B "$paper/internal_checks.py"
lake exe cache get Mathlib.Data.Nat.ModEq Mathlib.Data.Fintype.Powerset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.SpecialFunctions.Pow.Continuity Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Girth Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Data.Finset.Card Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.Sum Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Combinatorics.SimpleGraph.CycleGraph Mathlib.Combinatorics.SimpleGraph.Sum
python3 -B "$paper/verify.py" --joint
```

The verification driver uses one fresh directory for both the original and added sources, dependency-order compilation, automatic implicit variables disabled, warnings as errors, a placeholder scan and Lean.collectAxioms. The --joint option imports all 25 roots together for the final recursive audit and a single leanchecker --fresh replay. Omit it to replay all 25 roots separately. The --ci mode uses the parent repository’s dependency cache after comparing the pinned manifest and toolchain byte for byte. Neither mode imports previously built paper files. The verification record includes the separate earlier replays, a full clean build and a fresh replay of the combined environment with matching module bytes. Log ordering and timings vary. Recursive axiom checks permit only propext, Classical.choice and Quot.sound.

The internal checks compare ordinary and half-unit star distances, test a long connected route of a modular graph, and check exact sphere sizes. The ordered-path checks compare 1,488 ordered paths and their critical edges against independent shortest-path searches. They test the exact-girth coloring for γ=1 through 1,000 and 100 loss ratios using exact exponents. The earlier independent construction checks build unit-edge products of orders 600, 1,200, 39,400 and 75,400. They check the short-cycle exclusion in the full graphs, examine 600 endpoint pairs across different deletion masks by breadth-first search and compare the odd rounding estimate at 10,400 rational inputs. They also test 13,377 multisets of modular labels and compare complete directed reachability matrices for 15 replacements across three padded examples. The port tests enumerate every reachable ordered pair in two 320-vertex weighted graphs and check two 352-vertex imbalanced products. A 13,950-vertex example checks all unowned metric hops in the selected connected component by two separate shortest-path algorithms. The four-hop distance is 55, versus input distance 45 and predicted minimum 53. The original-family tests include 500-vertex and 355,752-vertex weighted examples and 1,260 directed queries. The supplemental tests independently enumerate 4,917 double-hit cases, check 1,000 reserved cycles, test 3,304 simple paths (448 exit and return), and evaluate 7,900 recurrence indices. The independent tests use a greedy insertion implementation and breadth-first distances. They include every simple labeled graph through four vertices with every pair of samples at γ=1 and 240 larger seeded graphs. They check exact nearest access after the forest, touched clusters, the numerical recurrences and higher sampling prices. These tests are separate from the Lean proofs and do not exhaust all histories. The archive is self-contained apart from the pinned Lean and mathlib dependencies.
