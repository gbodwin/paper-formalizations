# Source ledger • Epic Fail • C20

Use [arXiv:2209.03675v2](https://arxiv.org/pdf/2209.03675v2), dated 15 November 2022. All 31 numbered results, eight definitions and two open questions appear below. The two algorithms and both appendices are included. The ledger records conditions, repairs and counterexamples alongside established bounds.

Names are relative to EpicFail. The [proof map](STATEMENTS.md) explains the dependencies and [signatures](signatures.log) give the exact hypotheses. The [register](CORRECTIONS.md) supplies the counterexamples. PaperLab offers direct source jumps for each listed name.


| Source | Scope | Lean entry points |
|---|---|---|
| Definition 1 | Weighted subgraph with both distance inequalities | `Spanner` |
| Definition 2 | Metric weights and optimality on a fixed input | `Emulator`, `WeightChoice.optimal` |
| Definition 3 | Delete the same faults in input and spanner | `EFTSpanner`, `EFTSpanner.toEFT` |
| Definition 4 | All emulator edges persist. Failed-edge weights can stay equal | `EFT`, `Review.walk_iff`, `WeightChoice.arbitrary`, `WeightChoice.unchanged`, `Review.WalkEFT` |
| Definition 5 | Oriented representatives preserve the unordered block budget | `Double`, `Pairs.equivalence` |
| Definition 6 | Two outward chains and either middle-edge rounding. A cross-arm block is possible | `Odd.SCUM`, `Rounded.SCUM`, `ChainReading.outward_blocked` |
| Definition 7 | Unordered distinct paths modulo reversal | `Odd.ExactMeets` |
| Definition 8 | Long and short demands including the two-edge minimum | `Search.Request`, `Search.feasible_iff` |

| Source | Scope | Lean entry points |
|---|---|---|
| Theorem 1.1 | Cited comparison. Upper bound checked. The general lower reduction assumes dense high-girth inputs. The stretch-five baseline is unconditional | `Review.one_one_upper`, `Review.one_one_lower`, `Wenger.baseline` |
| Theorem 1.2 | Stretch five via the candidate-survival rule in §2.1 | `Review.one_two` |
| Corollary 1.3 | Free range at exponent 2/9 | `Review.one_three` |
| Theorem 1.4 | Every positive odd k, with a polynomial coefficient | `Review.one_four_poly`, `Odd.polynomial_identity` |
| Corollary 1.5 | Free range at exponent 2/(k(k+1)) | `Review.one_five` |
| Theorem 1.6 | Upper for f ≥ 1. Matching lower for 1 ≤ f < n | `Review.one_six_upper`, `Review.one_six_lower`, `Review.oversized` |
| Theorem 1.7 | Saturation at min(f,n−1), n ≥ 2 | `lower_all`, `Review.one_seven`, `Review.oversized` |
| Open Question 1.8 | Open. Necessary exponent ceiling only for even k ≥ 4 | `Rates.ceiling` |
| Open Question 1.9 | Open. Supremum bounds for odd k ≥ 3, improved at k = 3. All exponents at k = 1 | `Rates.odd_range`, `Rates.five_range`, `Rates.one_free` |

| Source | Scope | Lean entry points |
|---|---|---|
| Algorithm 1 | Literal and candidate-survival readings separated | `Fan.output`, `greedy_certificate` |
| Theorem 3.1 | Stretch for either reading | `algorithm_one_correct` |
| Lemma 3.2 | Literal reading refuted on K₂,₁₀. Candidate survival restores blocking | `Pairs.failure`, `algorithm_one_blocks`, `Fan.count`, `Fan.literal_counterexample` |
| Theorem 4.1 | Finite stretch-five sparsity budget | `Three.theorem_four_one` |
| Theorem 4.2 | Finite odd-k sparsity budget | `Odd.poly_sparsity`, `Odd.polyFactor` |
| Claim 4.3 | Iterative peeling, order independence and half survival | `Odd.Peel.unique`, `Odd.iterative_half` |
| Lemma 4.4 | Dense count with a separate sparse branch. Zero faults alone do not ensure density | `Rounded.mean_branch`, `Odd.zero_count` |
| Lemma 4.5 | Sharper full meet count at k = 3 | `Odd.all_three` |
| Lemma 4.6 | Full odd-k meet count with positive fault parameter and separate k = 1 case | `Odd.all_odd`, `Odd.no_one_meet` |
| Lemma 4.7 | Upper bound on all unordered meets suffices for aligned collisions in the dense branch | `Rounded.average_comparison` |
| Lemma 5.1 | Forced middle pair with crossings excluded | `Three.meet`, `Three.no_cross` |
| Lemma 5.2 | Internal disjointness for length three | `Odd.three_meet` |
| Lemma 5.3 | At most f+1 common neighbors under the corresponding partner bound | `Three.common_bound` |
| Lemma 6.1 | Local latest-edge exchange via a cycle | `Odd.exchange` |
| Lemma 6.2 | Short count extended to trails with explicit f+1 factors | `Odd.short_count` |
| Lemma 6.3 | Dependence on second length retained. Uniform reading refuted for k = 3, f = 1 | `Odd.mean_legs`, `Pack.no_uniform` |
| §6.2 | Shared suffix argument and combination of powers repaired | `Odd.tight_power`, `Odd.all_odd` |

| Source | Scope | Lean entry points |
|---|---|---|
| Lemma 7.1 | Direct-edge exception repaired. Four searches and retry agree on feasibility for distinct terminals | `Search.Segments.direct_example`, `Search.Segments.same_verdict`, `Search.adjacent` |
| Theorem 7.2 | Feasibility and t-approximation for distinct terminals with natural cutoffs | `Search.theorem_seven_two`, `Work.approximation` |
| Algorithm 2 | List program and explicit comparison-model recurrence. Bit and compiler costs excluded | `Work.construct`, `Work.polynomial`, `Search.build`, `Search.build_spec` |
| Lemma 7.3 | Stretch on the computed output | `expensive_accept`, `Work.end_to_end` |
| Lemma 7.4 | Double-blocking certificate and algorithmic edge bounds | `Work.end_to_end`, `Work.five`, `Work.odd` |
| Theorem 8.1 | Bipartite construction, padding and saturation | `lower_all` |
| Theorem 8.2 | Rounded cloud construction for 1 ≤ f < n | `Incidence.theorem_eight_two` |
| Claim 8.3 | Project to the base graph and exclude backtracking | `Cloud.obstruction`, `Short.three` |
| Claim 8.4 | Corrected two-sided fault groups and charging argument | `Cloud.dichotomy_refined`, `Cloud.Thin` |
| Lemma A.1 | Unrestricted normalization refuted. Dense repair with explicit retention | `Appendix.sparse_counterexample`, `Odd.normalization` |
| Appendix B.1 | Full static-weight obstruction for previously finite pairs. One fixed unused shortcut alone is insufficient | `FixedWeights.impossible`, `FixedWeights.criterion`, `FixedWeights.separation` |
| Appendix B.2 | Conditional networking interpretation. Shortest-path routing supplies the model's edge weights | `Review.metric_check` |

The cited literature, comparison table, operational behavior of routing protocols and conjectural input families remain external. The figures illustrate the arguments. No claim about real network convergence follows from the mathematical proofs. The ledger concerns material mathematical assertions. It makes no claim of a separate Lean theorem for every sentence or figure.
