# Statement and dependency map

For a single entry per numbered statement see the [source ledger](LEDGER.md).

The reference is [arXiv:2209.03675v2](https://arxiv.org/pdf/2209.03675v2). All declaration names below are relative to `EpicFail`. Files live in [EpicFail/](EpicFail/). The [signature listing](signatures.log) shows explicit Lean types and assumptions for the main entry points. For edge bounds, the intermediate proofs use natural-number powers to avoid rounding assumptions. The review statements turn the main estimates back into real powers, including the sum of all four terms of Theorem 1.4.

## Representation

| Paper | Lean entry point | Interpretation |
|---|---|---|
| Definitions 1–2 | [Metric.lean](EpicFail/Metric.lean) · `Spanner`, `Emulator` | The former uses a subgraph and inherited weights. The latter allows shortcuts and updates their weights to input distances. |
| Definitions 3–4 | [Metric.lean](EpicFail/Metric.lean) · `EFTSpanner`, `EFT`, `EFTSpanner.toEFT` | The quantifiers include every subset of input edges up to the budget. Emulator edges are retained even when a fault also names one of those edges. |
| Distance check | [WalkReview.lean](EpicFail/WalkReview.lean) · `Review.metric_check` and [Statements.lean](EpicFail/Statements.lean) · `Review.walk_iff` | Proves equality of the custom distance with the infimum of weight sums over mathlib walks and equivalence of the two formulations of fault tolerance. |
| Definition 5 | [Cycles.lean](EpicFail/Cycles.lean) · `Cycle`, `Last`, `Double` and [UnorderedBlocks.lean](EpicFail/UnorderedBlocks.lean) · `Pairs.equivalence` | A simple cycle is tested by its edge set. Ranks resolve ties. Orient each pair from later to earlier. The original unordered and oriented formulations admit exactly the same block budgets. |
| Definition 6 | [SCUM.lean](EpicFail/SCUM.lean) · `Odd.SCUM` | Two lists of h vertices extend outward from a marked edge. The list formed by reversing the first arm, crossing the edge and following the other arm has no repeated vertices. Both chain checks include the marked edge. |
| Definition 7 | [AllPaths.lean](EpicFail/AllPaths.lean) · `Odd.IsMeet` and [Unoriented.lean](EpicFail/Unoriented.lean) · `Odd.ExactMeets` | The oriented presentation uses the same start and finish. The encoding takes unordered pairs under reversal, then unordered pairs of paths. |
| Definition 8 | [DoubleCut.lean](EpicFail/DoubleCut.lean) · `Search.Request` and [PathBridge.lean](EpicFail/PathBridge.lean) · `Search.feasible_iff` | The lower cutoff of two edges applies only to the short constraint. For missing-edge queries the path and cycle formulations have the same feasible sets. Terminals are distinct. |

## Main claims

| Paper | Lean entry point | Proof route |
|---|---|---|
| Theorem 1.1, cited result | [RemainingStatements.lean](EpicFail/RemainingStatements.lean) · `Review.one_one_upper`, `Review.one_one_lower` | [BaselineUpper](EpicFail/BaselineUpper.lean) uses greedy spanners and [Moore](EpicFail/Moore.lean) counts nonbacktracking paths. [BaselineLower](EpicFail/BaselineLower.lean) expands each affordable shortcut into at most 2k−1 edges. Every edge of an input of girth greater than 2k must be represented. The density premise is conditional in general. |
| Theorem 1.2 and Corollary 1.3 | [Statements.lean](EpicFail/Statements.lean) · `Review.one_two`, `Review.one_three` | [Five](EpicFail/Five.lean) combines the corrected greedy certificate and the sharper length-three dispersion estimate. The corollary permits every fixed positive integer multiplier K in the fault range. |
| Discussion after Corollary 1.3 | [FreeFive.lean](EpicFail/FreeFive.lean) · `Wenger.witness`, `Wenger.baseline` | [Wenger](EpicFail/Wenger.lean) constructs a bipartite graph over a prime field. [GirthSix](EpicFail/GirthSix.lean) rules out lengths three through six. Bertrand's postulate and isolated padding give all n ≥ 16. This case needs no girth conjecture. |
| Theorem 1.4 | [PolyReview.lean](EpicFail/PolyReview.lean) · `Review.one_four_poly` | The unconditional statement uses [PolyOdd](EpicFail/PolyOdd.lean) and [Polynomial](EpicFail/Polynomial.lean). It quantifies over every positive odd k. The earlier `Review.one_four` is also valid with a larger constant. |
| Corollary 1.5 | [Statements.lean](EpicFail/Statements.lean) · `Review.one_five` | [OddBudget](EpicFail/OddBudget.lean) compares powers. [GeneralOdd](EpicFail/GeneralOdd.lean) discharges the budget. [RealPowers](EpicFail/RealPowers.lean) handles fractional exponents and explicit rounding. |
| Theorem 1.6 | [RemainingStatements.lean](EpicFail/RemainingStatements.lean) · `Review.one_six_upper`, `Review.one_six_lower` | [Two](EpicFail/Two.lean) proves the upper estimate directly. The lower uses Theorem 8.2. The upper assumes f ≥ 1 and the lower assumes 1 ≤ f < n. |
| Theorem 1.7 | [RemainingStatements.lean](EpicFail/RemainingStatements.lean) · `Review.one_seven` | The real-power review statement uses f < n and stretch 2k−1. The stronger `lower_all` in [Lower](EpicFail/Lower.lean) works simultaneously for every finite integer stretch and includes a saturated variant. |

## Algorithms and sparsity

The sparsity arguments in Theorems 4.1 and 4.2 start with a simple graph H, distinct edge ranks and a double-blocking set with at most f times the number of edges. The integer b bounds the individual terms after clearing exponents. Theorems 1.2 and 1.4 then choose the least such b and convert back to a real sum. The constants allow for rounding.

| Paper | Lean entry point | What is checked |
|---|---|---|
| Algorithm 1, Theorem 3.1 | [Greedy.lean](EpicFail/Greedy.lean) · `sorted_exists`, `algorithm_one_correct` | Greedy traversal and distance guarantees under both readings of the conditional. |
| Lemma 3.2 | [Blocking.lean](EpicFail/Blocking.lean) · `algorithm_one_blocks`, `greedy_certificate` | With the candidate excluded from the fault set, the certificate has at most f times the edge count. [Counterexample](EpicFail/Counterexample.lean) and `Pairs.failure` refute the literal reading with the original unordered definition. |
| Theorem 4.1 | [Five.lean](EpicFail/Five.lean) · `Three.theorem_four_one` | The natural upper budget b satisfies b³ ≥ n⁴, b⁵ ≥ n⁶f³ and b ≥ nf. The result is at most 48b edges. |
| Theorem 4.2 | [PolyOdd.lean](EpicFail/PolyOdd.lean) · `Odd.poly_sparsity` | For k = 2h+1, require b^k ≥ n^(k+1), b^(k+2) ≥ n^(k+3) f^k, b^(k+1) ≥ n^(k+2) f^(h+1) and b ≥ nf. The result is at most `Odd.polyFactor h` times b. The term `Odd.DispersionInput` in [OddReduction](EpicFail/OddReduction.lean) is discharged by [GeneralMeets](EpicFail/GeneralMeets.lean). |
| Claim 4.3 | [Core.lean](EpicFail/Core.lean) · `Odd.core_half` | A core edge has a dense witness in its rank prefix. At least half the edges qualify at the prescribed threshold. |
| Lemma 4.4 | [Arms.lean](EpicFail/Arms.lean) and [SCUM.lean](EpicFail/SCUM.lean) · `Odd.counting` | With partner bound m, degree threshold D and branching q, require 2nD ≤ the edge count and (2m+2)(h+1)+q ≤ D. The generated records are valid and count at least half the edge count times q^(2h). [Spine](EpicFail/Spine.lean) proves injectivity into vertex sequences. |
| Lemmas 4.5–4.6 | [Unoriented.lean](EpicFail/Unoriented.lean) · `Odd.all_three`, `Odd.all_odd` | The k = 3 case uses the row bound in [Three.Clean](EpicFail/SmallCycles.lean). For odd k ≥ 3, the general estimate uses f ≥ 1, at most 4f partners per edge and maximum degree at most 24D. Both count the entire unordered meet set. [Boundary](EpicFail/Boundary.lean) handles k = 1. For f = 0, the final odd-k sparsity proof uses the bound at f = 1 with the same budget. |
| Lemma 4.7 | [Wrapup.lean](EpicFail/Wrapup.lean) · `Odd.lemma_four_seven` | From an upper cover of size M, either q^k ≤ 4n or q^(2k) ≤ 64M. Put M ≤ α n² for the paper's comparison. |
| Lemmas 5.1–5.2 | [Meet.lean](EpicFail/Meet.lean) · `Three.meet` and [AllThree](EpicFail/AllThree.lean) · `Odd.three_meet` | The forced middle pair and internal disjointness include the equal-rank and opposite-orientation cases. |
| Lemma 5.3 | [Common.lean](EpicFail/Common.lean) · `Three.common_bound` | At most m+1 common neighbors under the row bound m. [Dispersion](EpicFail/Dispersion.lean) and [Count](EpicFail/Count.lean) combine the estimates for the sharper stretch-five theorem. |
| Lemmas 6.1–6.2 | [Exchange.lean](EpicFail/Exchange.lean) · `Odd.exchange` and [TrailBound.lean](EpicFail/TrailBound.lean) · `Odd.short_count` | Extract a simple cycle containing a designated latest edge. The count extends to trails with at most one outgoing block per edge. |
| Lemma 6.3 | [LegCount.lean](EpicFail/LegCount.lean) · `Odd.leg_count` | For lengths i and j+1 with 2i+1 ≤ k, the bound is (i+1)((m+1)(k+1)2)^i D^j with maximum degree D. The two legs end together. The first is simple and chain-unblocked. The second can be a walk and cannot be a suffix of the first. See the length qualification in the register. |
| §6.2 | [Forced](EpicFail/Forced.lean), [Positions](EpicFail/Positions.lean), [MeetCover](EpicFail/MeetCover.lean), [AllMeets](EpicFail/AllMeets.lean) | The marked edge is internal. If a whole second leg is a suffix, it equals the corresponding first arm. The proof sums over positions and orientations. |
| Lemma 7.1 | [Search](EpicFail/Search.lean), [DoubleCut](EpicFail/DoubleCut.lean) · `Search.witness`, `Search.yes` | For distinct terminals, a full vertex list and short cutoff at most the long cutoff, bounded BFS from the target returns a violation or certifies feasibility. This includes adjacent terminals. |
| Theorem 7.2 | [Solver](EpicFail/Solver.lean) · `Search.theorem_seven_two` | The solver adds at most the optimum number of paths and achieves the t-approximation. [Approx](EpicFail/Approx.lean) supplies the charging invariant. |
| Algorithm 2, Lemmas 7.3–7.4 | [Executable](EpicFail/Executable.lean), [AlgorithmTwo](EpicFail/AlgorithmTwo.lean), [Boundary](EpicFail/Boundary.lean) · `Search.build_with_cost` | The solver meets the required cycle conditions, the traversal provides the stretch and block certificate, and sparsity follows with the extra 2k−1 factor. The separate stretch-five result is `Search.algorithm_two_five`. [Probe](EpicFail/Probe.lean) and [Complexity](EpicFail/Complexity.lean) prove the polynomial table-inspection bound. |
| Theorem 8.1 | [Lower.lean](EpicFail/Lower.lean) · `lower_all` | Disjoint complete bipartite components and padding handle rounding and force every input edge. |
| Theorem 8.2 | [StretchThree.lean](EpicFail/StretchThree.lean) · `Incidence.theorem_eight_two` | [Incidence](EpicFail/Incidence.lean) supplies a prime-field base, cloud blowup and padding. Small parameters use the saturated construction. |
| Claims 8.3–8.4 | [Cloud](EpicFail/Cloud.lean) · `Cloud.obstruction`, `Cloud.dichotomy`, `Cloud.dichotomy_refined` | [Short](EpicFail/Short.lean) checks the distance obstruction. [Charges](EpicFail/Charges.lean) sums the corrected two-sided charge and proves the global edge comparison. |
| Lemma A.1 | [Appendix](EpicFail/Appendix.lean) · `Appendix.sparse_counterexample` and [Normalization](EpicFail/Normalization.lean) · `Odd.normalization` | Counterexample for unrestricted sparse inputs. In the dense regime, repeated block pruning, vertex splitting, peeling and restriction to active vertices give the corrected result. |

## Additional reductions checked in C17

| Paper | Lean entry point | Interpretation |
|---|---|---|
| §1, Definition 4 | [WeightChoice](EpicFail/WeightChoice.lean) · `WeightChoice.optimal`, `WeightChoice.arbitrary`, `WeightChoice.unchanged`, `WeightChoice.separation` | Canonical weights suffice. A triangle shows equality after a failure. Another separates greedy emulation from fault-tolerant spanning. |
| §1.3, necessary bounds | [FreeRange](EpicFail/FreeRange.lean) · `Rates.Fits`, `Rates.FreeAt`, `Rates.necessary`, `Rates.bounded_three`, `Rates.ceiling`, `Rates.three_ceiling` | Uniform constants over graphs and integer budgets yield c ≤ 1/k for k ≥ 2 and c ≤ 0 at stretch three. |
| §1.3, odd exponents | [FreeRange](EpicFail/FreeRange.lean) · `Rates.odd_free`, `Rates.five_free`, `Rates.odd_range`, `Rates.five_range`, `Rates.one_free` | Supremum bounds for odd k ≥ 3, improved at k = 3. At k = 1 all exponents work. |
| Claim 4.3, iteration | [Peeling](EpicFail/Peeling.lean) · `Odd.Peel`, `Odd.peel_exists`, `Odd.Peel.greatest`, `Odd.Peel.unique`, `Odd.survives`, `Odd.iterative_half` | Every order of low-degree deletions gives the same remaining edge set and preserves the dense witness. |
| Definition 6, chain direction | [ChainReading](EpicFail/ChainReading.lean) · `ChainReading.oriented`, `ChainReading.valid`, `ChainReading.ordered`, `ChainReading.outward_blocked`, `ChainReading.unblocked_not_chain` | Single directed chain versus two outward arms. The latter can admit a block between arms. |
| Definition 6, Lemmas 4.4 and 4.7 | [Rounded](EpicFail/Rounded.lean) · `Rounded.SCUM`, `Rounded.line_inj`, `Rounded.counting`, `Rounded.lemma_four_seven`, `Rounded.mean_branch`, `Rounded.average_comparison` | Both middle-edge roundings. An upper bound on unordered meets also controls the aligned pairs used by the collision proof. |
| Lemmas 4.4 and 6.3, mean degree | [Average](EpicFail/Average.lean) · `Odd.mean_branch`, `Odd.zero_count`, `Odd.mean_legs` | Dense versus sparse split, matching boundary case and explicit dependence on the second path length. The C18 proof below rules out length uniformity. |
| Lemma 7.1 and Theorem 7.2, list costs | [ListSearch](EpicFail/ListSearch.lean) and [ListSolve](EpicFail/ListSolve.lean) · `Work.bfs_spec`, `Work.check_spec`, `Work.approximation` | Scanning edge and fault lists, testing constraints and finding a feasible t-approximation for distinct terminals with short cutoff no larger than the long cutoff. |
| Algorithm 2, complete execution | [ListBuild](EpicFail/ListBuild.lean) and [Ram](EpicFail/Ram.lean) · `Work.sorted`, `Work.construct`, `Work.polynomial`, `Work.end_to_end`, `Work.odd`, `Work.five`, `Work.three` | Includes sorting by a supplied comparator. The cost bound, stretch, certificate and size estimates concern the very same output. |

## Lemma 6.3 in C18

All six modules below are new. The counterexample uses the same graph, degree, block and path definitions as the earlier upper estimates.

| Paper | Lean entry point | Interpretation |
|---|---|---|
| Lemma 6.3, induced graphs | [Pack](EpicFail/Pack.lean) · `Pack.allowed`, `Pack.proj`, `Pack.graph`, `Pack.induced`, `Pack.faithful` | One full copy and 128 induced copies, with injective projection inside each tag. |
| §4.1, degree and size | [Pack](EpicFail/Pack.lean) · `Pack.order`, `Pack.degree`, `Pack.incident_degree`, `Pack.size` | The neighbor count equals the incident edge count. Summing degrees yields the exact number of edges. |
| Definition 5, girth | [PackGirth](EpicFail/PackGirth.lean) · `Pack.project`, `Pack.girth`, `Pack.no_blocks` | Paths in one copy project to simple paths. The [Wenger calculation](EpicFail/GirthSix.lean) excludes short cycles, so empty blocks work for every ranking. |
| Lemma 6.3, simple paths | [LongLegs](EpicFail/LongLegs.lean) · `LongLegs.grow`, `LongLegs.valid`, `LongLegs.many`, `LongLegs.Pair`, `LongLegs.pair`, `LongLegs.packed` | Distinct extensions avoid every used vertex. Group by terminal and pair with the trivial first path. Both subpath orientations are excluded. |
| Lemma 6.3, normalized count | [LegRatio](EpicFail/LegRatio.lean) · `LongLegs.mean`, `LongLegs.mean_bounds`, `LongLegs.ratio`, `LongLegs.cubic`, `LongLegs.escape` | The ratio is at least 2^m/(8q²). It exceeds A for m = floor(q/2) ≥ 10 and m > 72A. |
| Lemma 6.3, full family | [LongFamily](EpicFail/LongFamily.lean) · `Pack.exact_mean`, `Pack.regular`, `Pack.full_count`, `Pack.Family`, `Pack.family` | Combine the mean and regularity inequalities with the path count on the 2q³ vertices of the full graph. |
| Lemma 6.3, quantifiers | [NoUniform](EpicFail/NoUniform.lean) · `Pack.prime_family`, `Pack.counterexample`, `Pack.Uniform`, `Pack.no_uniform` | Refute uniformity for every positive density constant, arbitrary size threshold, k = 3, f = 1 and L₁ = 0. [Average](EpicFail/Average.lean) retains the length-dependent upper estimate `Odd.mean_legs`. |

## Lemma 7.1 in C19

Each entry is relative to EpicFail. In these files k denotes the short cutoff ℓ.

| Paper | Lean entry point | Interpretation |
|---|---|---|
| Lemma 7.1, shortest segments | [Segments](EpicFail/Segments.lean) · `Search.Segments.least`, `Search.Segments.shortest`, `Search.Segments.via`, `Search.Segments.disjoint` | The returned path is shortest. Segment overlap would give an earlier path avoiding F. |
| Lemma 7.1, joining and splitting | [Splice](EpicFail/Splice.lean) · `Search.Segments.splice`, `Search.Segments.split`, `Search.Segments.stitch`, `Search.Segments.orient`, `Search.Segments.take_segments`, `Search.Segments.oriented_hit` | The joined path is simple with exactly one hit. Conversely the two clean pieces certify a successful orientation. |
| Definition 8, lower cutoff | [FourSearch](EpicFail/FourSearch.lean) · `Search.Segments.raw`, `Search.Segments.candidate`, `Search.Segments.raw_hit`, `Search.Segments.detects`, `Search.Segments.direct_example` | Both orientations are tried. The only too-short return uses the direct edge as the exception. |
| Lemma 7.1, feasibility | [FourSearch](EpicFail/FourSearch.lean) · `Search.Segments.four`, `Search.Segments.witness`, `Search.Segments.yes`, `Search.Segments.correct`, `Search.Segments.same_verdict` | Any returned path violates the stated demand. Absence of a witness is equivalent to feasibility. The earlier retry test agrees on the decision. |
| Lemma 7.1, inspections and Algorithm 2 | [FourCost](EpicFail/FourCost.lean) · `Search.Segments.missing`, `Search.Segments.scans`, `Search.Segments.scans_spec`, `Search.Segments.measured`, `Search.Segments.inspections` | The direct-edge guard changes no missing-edge scan. The separate instrumented program charges at most four BFS calls per failed edge in addition to the initial search. |

## Appendix B.1 in C20

| Paper | Lean entry point | Interpretation |
|---|---|---|
| Appendix B.1, static weights | [FixedWeights](EpicFail/FixedWeights.lean) · `FixedWeights.Static`, `FixedWeights.forced`, `FixedWeights.compare`, `FixedWeights.incompatible`, `FixedWeights.impossible` | All emulator weights fixed before faults. A finite pair that can be disconnected rules out stretch even with arbitrary alternative routes. |
| Appendix B.1, exact boundary | [FixedWeights](EpicFail/FixedWeights.lean) · `FixedWeights.criterion` | Supplementary characterization for positive integer stretch without a size constraint. No claim of sparse static emulation. |
| Appendix B.1, single shortcut | [FixedWeights](EpicFail/FixedWeights.lean) · `FixedWeights.hybrid`, `FixedWeights.hybrid_exact`, `FixedWeights.separation` | A path with one redundant shortcut distinguishes one fixed weight from all weights fixed. The hybrid example uses arbitrary assignments under [WeightChoice](EpicFail/WeightChoice.lean) · `WeightChoice.arbitrary`. |

The empirical routing discussion in Appendix B.2 and the open questions stay outside the proof scope. The exponent bounds do not settle the open questions. All main existence statements are independent of the conjectural premise used for the general comparison in Theorem 1.1.
