# Review and validation record

## Independent C20 review

An independent AI reviewer compared [FixedWeights.lean](EpicFail/FixedWeights.lean) with Appendix B.1 and Definition 4 and gave a pass. The reviewer confirmed the two different orders of quantification, the finite pre-fault condition, the distinction between an unused shortcut and the entire weighted graph, and the unrestricted-size qualification on the additional criterion. This was a read-only mathematical review. The compilation, recursive trust audit and kernel replays ran separately.

The reviewer found no additional material original mathematical claim missing after B.1. The [source ledger](LEDGER.md) records the remaining scope limits. In particular, the open questions remain open, the high-girth premise for the general baseline remains a premise and the routing discussion in B.2 is conditional on the network model. Figures and the operational discussion of implementations are illustrative. The coverage assessment does not certify every sentence as a separate declaration.

## Independent C19 review

An independent AI reviewer gave the four new modules a pass after comparing them with Definition 8, Lemma 7.1 and its proof on [page 20](https://arxiv.org/pdf/2209.03675v2#page=20). The reviewer checked shortest-path optimality, disjointness, exact use of one failed edge, completeness in both orientations, and the one-edge false positive. The review also checked that the missing-edge queries in Algorithm 2 are unaffected by the guard.

The review was read-only. The build and kernel replays ran separately. Agreement with the earlier implementation concerns the feasibility decision. Neither identical witnesses nor identical later greedy choices follow. The inspection estimate counts BFS probes alone.

The [executable regression test](examples/FourCheck.lean) fixes terminals 0 and 3. Each of six possible edges is absent, present and surviving, or present and failed. For all 729 assignments and five cutoff pairs, both verdicts agree with testing all five simple paths directly. The test also checks every returned four-search witness, equality with the instrumented result, and the inspection bound. A separate case requires the reverse orientation. These examples supplement the universal proof.

## Independent C18 review

An independent AI reviewer compared all six new Lean modules with §4.1, Definition 5 and Lemma 6.3 of [arXiv v2](https://arxiv.org/pdf/2209.03675v2) and the mathematical construction in C17. The reviewer gave a pass and found no substantive defect. This was a read-only mathematical review. The verification run produced the compilation, trust and kernel replay evidence separately.

The reviewer checked the numbers of copies, the shared restriction on first coordinates, the exact order and edge count, preservation of simplicity under projection, girth and empty block budgets. The proof bounds every degree between d/4 and 16d and supplies d ≥ 3C for each prescribed C > 0. The endpoint argument counts only the 2q³ vertices of the full graph. Both paths are simple and the non-containment test excludes both orientations. The argument defeats every proposed nonnegative bound constant and starting size.

The conclusion concerns a uniform constant over all second lengths for fixed k = 3, f = 1 and first length zero. It leaves the paper’s fixed-length applications intact. The earlier mathematical counterexample is now checked through the final negation of the uniform estimate. The independent reviewer did not perform the build or either replay.

## Independent C17 review

An independent AI reviewer read the pinned paper and the additional source in two rounds. The first covered the exponent argument, comparison model and same-output guarantees. The second covered peeling, weights, chain interpretation, average-degree bounds and rounded paths. The verdict was a qualified pass. No substantive defect in the main results was identified. The reviewer also checked the separate mathematical argument on unbounded second lengths in the [register](CORRECTIONS.md). The authoring run handled compilation and replay separately.

The qualifications are material. The work bound concerns the explicit recurrence in the comparison model. The odd exponent bounds concern a supremum. Reversing an even path swaps the rounding convention, so the aligned collision count can omit some unordered meets. Every upper bound on the full set still bounds this subset. The path of length two illustrates a failure for a single directed chain. The two-arm converse and the unbounded matching family in the register are separate elementary arguments.

The C17 execution checks include a four-vertex input in increasing weight order with edge weights equal to the sums of the vertex labels. The sorted weights in reverse processing order are 5, 4, 3, 3, 2, 1. The work counter returns 3,527 against a budget of 427,479 at k = 3 and f = 1. Two additional runs with tied weights recover the earlier edge counts. The direct-edge test and a separate approximation run exercise the list solver.

## Prior C15 and C16 review

An independent reviewer compared the candidate with the [pinned arXiv PDF](https://arxiv.org/pdf/2209.03675v2). The first pass covered the 65-module C15 snapshot, including the main hypotheses, fault semantics, exponents, lower-bound witnesses, corrections, and validation workflow. The auditor gave a qualified pass and separately checked the strengthened coefficient. The follow-up covered the eight added modules in C16. The final independent source review passed. The auditor did not edit the project.

All 73 C16 source modules are reachable from the root. All nine dependency revisions matched the manifest at review. The auditor ran independent strict Lean import checks and checked the explicit degree-four coefficient by unfolding and normalization. The build and kernel replay results are documented separately in the accompanying logs. The independent source verdict preceded completion of the final replays.

| Point raised at review | Resolution in C16 |
|---|---|
| The high-girth lower-bound reduction in general needs a density premise. | For stretch five, Wenger.baseline now supplies the unconditional comparison for every n ≥ 16 using a finite-field construction, Bertrand's postulate and padding. The general statement retains the girth premise. |
| A bound on the number of partners should be invariant under the representation of unordered blocks. | Pairs.equivalence and Pairs.failure check the budget and counterexample with the literal unordered representation. |
| The odd-length argument starts at k = 3. | Odd.no_one_meet covers k = 1 and the main proof handles it separately. |
| Both unsaturated lower bounds fail if f/n is unbounded. | Review.oversized and the separate [oversized_simple check](examples/AuditChecks.lean) verify finite obstructions. The explicit lower bounds state the valid ranges. |
| The maximum-degree conversion in Lemma 6.3 depends on the second length. | The [correction register](CORRECTIONS.md) records that qualification. The applications have bounded length. |
| The extra cost of the executable variant should use the improved polynomial coefficient. | Search.build_with_cost combines correctness, sparsity and the inspection bound for the same output. |

The foundational allowlist is propext, Classical.choice and Quot.sound. The presence of classical choice in dependencies is compatible with evaluation of the executable routines. A computability or bit-complexity claim for every mathematical definition would go beyond this check.

## Execution checks

The independent reviewer evaluated the solver on small graphs. [Checks.lean](examples/Checks.lean) reproduces the following tests. None of the library proofs depends on example output.

* With the sole edge of a two-terminal query already hit, there is no violation.
* In a triangle with one hit on the two-edge route, the path through vertex 2 witnesses a demand of two.
* On the complete graph with four vertices at k = 3, the traversal retains three edges at f = 0 and six at f = 1.
* On that latter run, the instrumented traversal returns six edges and records 708 table inspections. The general bound evaluates to 48,510.

## How to inspect a claim

After following the [build instructions](README.md#reproduce-the-checks), use a separate Lean file that imports EpicFail. The following commands show a real-exponent result, its assumptions, and the literal pseudocode counterexample.

```lean
import EpicFail
#print EpicFail.Review.WalkEFT
#check EpicFail.Review.one_four_poly
#print axioms EpicFail.Review.one_four_poly
#check EpicFail.Pairs.failure
#check EpicFail.Search.build_with_cost
```

The strict audit inspects all declarations by defining module, including private and automatically generated declarations. The additional `#print axioms` lines are selected readable summaries. Project replay uses the imported environment for each module. The fresh check replays the root's declarations and transitive imports into an empty kernel environment. A replay certifies the formal declarations under Lean's foundations. The statement map and reviewer checks address their correspondence to the paper.
