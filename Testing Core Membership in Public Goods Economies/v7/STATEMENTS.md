# Statement map for arXiv 1705.01570v1

[Combined statement map and current scope](../README.md) · v7


Page numbers refer to the 18 PDF pages, with the title page numbered 1. The [pinned paper](https://arxiv.org/pdf/1705.01570v1) is the only version used. The line references index the independently repeated text extraction described in `source.json`. Rendered pages 6, 7, 11 and 12 were checked for order symbols, program signs and pseudocode. All names below are in `PublicGoods`, usually its `Economy` namespace.

The [author review](AUTHOR-REVIEW.md) covers the latest reductions, the projected Lemma 18 example and the bounded-set qualification of Claim 3. The following sections describe the unchanged proof layers, newest first.

## Sixth checkpoint

Theorems 3 and 17, represented inputs and the replacement for Program 4.

[COMPLEXITY.md](COMPLEXITY.md) gives the explicit input, coefficient and ticket sizes. The following extension uses the rational tables of the fourth and fifth checkpoints. It formalizes a reduction for the corrected controller.

| Step | Lean modules and statements in PublicGoods.Exact.Bits |
|---|---|
| Arithmetic | Height and DetWidth prove `pay_width`, `bitTest_iff` and `basic_width` for evaluations, exact thresholds and determinant ratios. |
| External contract | CompactLP and BitContract define `Verify`, `Standard` and `shortCheck`. Theorems `optimal`, `shortCheck_sound` and `standard_checked` separate soundness from the provider guarantee. |
| Jobs | OpeningJobs and GainJob implement the floor and gain. PriceJob and PriceWidth prove the real-array price reply and its size. PackJob and PackWidth prove the residual reply and its size. EnvelopeBits assembles all four bounds. |
| Controller | Metered, LoopReduction and LPReduction define `reduceLP` and prove `reduction`, including the typed controller trace, all-real decision, 3n+2 requests and `communication` bound. |
| Validation | RangeJob proves `range_cost`, `validate_iff` and `complete_spec`. AcceptedLP proves `accepted` for any provider with successful checks. |
| Checking work | CheckerCost proves `Work.measured_check`, `measured_cost`, `work_bound`, `partial_primal` and `partial_dual`. |
| Restatement | Independent.lp_check, Independent.any_supplier and Independent.bounded_controller in checks/Fidelity.lean. |

## Fifth checkpoint

This refinement implements the corrected controller on the represented subclass. [BATCH.md](BATCH.md) describes the proof, precise request contract and costs.

| Passage | Added evidence | Interpretation |
| --- | --- | --- |
| Theorems 3 and 17, initial checks and Program 3 | `InitialCalls`, `CappedAssembly` | `floor_spec`, `grand_spec` and `projected_gain` certify the scalar and gain replies. |
| Replacement for Program 4 and Lemmas 20–21 | `MatrixPrice`, `Tagged`, `TaggedBound`, `MarginGrid`, `GridMargin`, `RationalDual` | Dual weights come from row operations. `pricesQ_checked` and `priceCheck_sound` supply a real universal margin certificate, including zero caps. |
| Residual LP and safe deletion | `Least`, `FlowRows`, `ResidualSet`, `RationalPack` | The feasible residual set has a least element. `packQ_spec` characterizes the unique optimal packet by executable equality. |
| Algorithm 1, corrected batch version | `RationalProgram`, `RationalRounds`, `RationalBatch` | `batchQ_spec` proves a legal execution, exact stability and at most 3n+2 requests for valid represented input with n ≥ 1. `validatedBatch_spec` covers returned records. |
| Independent coordinate checks | `checks/Fidelity.lean` | `rational_controller` compares both rational classifiers with the original stability quantifiers. `checked_dual`, `reduction_equiv` and `checked_residual` check both replies using explicitly written sums and inequalities. |

## Fourth checkpoint

All new project results are in `PublicGoods.Exact`. This is a constructive extension for represented utilities. The earlier general theorems and counterexamples retain their scope.

| Passage | Added evidence | Exact interpretation |
| --- | --- | --- |
| Model and core definitions, §2 | `Envelope`, `Assemble`, `CoalitionLP` | `valid_iff` checks the range and positive cross coefficients. `economy` proves all model assumptions. `gain_block`, `block_gain` and `check_sound` cover real deviations and rational witnesses. |
| Program 3, Lemmas 18–19 | `AffineRows`, `Project`, `Recover`, `RationalLP`, `CappedAssembly` | `solution` proves global real optimality of a rational optimizer. `projected_gain` discharges the projected primal request with any valid rational cap and reference, including zero coordinates. |
| Theorems 3, 17 and Algorithm 1 | `Classify`, `CoalitionLP` | A separate exact algorithm enumerates coalitions. `classify_iff` and `classify_some` cover both verdicts. `classify_bound`, `upper_volume` and `stage_volume` count solver calls or rows. The v3 linear bound remains under its original contract. See [EXACT.md](EXACT.md). |
| Independent specification | `checks/Fidelity.lean` | `table_valid`, `table_verdict` and `table_max` check the validated interface, all-real stability and optimality by direct real inequalities. |

## Third checkpoint

| Passage | Additional proof | Meaning |
| --- | --- | --- |
| Theorems 3, 17 and Algorithm 1 | `Residual.lean`, `Packets.lean`, `Transport.lean`, `Batch.lean` | `hits_even_zero` removes the positivity branch. `survive_residual` proves safe simultaneous deletion. `pack_progress` proves the active cardinal strictly decreases and the first LP output tests nonemptiness. `Transport.batch_bound` checks every permitted solver and counts real response words, calls and controller instructions. The [access specification](ORACLE.md) gives all assumptions. |
| Same passages, dense-output qualification | `Heavy.lean`, `Tight.lean` | `mean_opt`, `sparse_drop`, `full_rounds`, `exact_payload` exhibit equality in the cubic output bound at every positive dimension for a particular valid solver. No lower bound for other algorithms is claimed. |
| Programs 3–4 and Lemmas 18–21 | `ThreeBlock.lean`, `Indispensable.lean`, `Ratios.lean` | `Trap.game` has strict spillovers and concave continuous payoffs in the cube. `stage3`, `pareto`, `singleton_safe`, `joint`, `indispensable`, `slope_limit`, `unique`, `both_rules` and `correct_hit` separate the failed normalized repair from the replacement. |
| Exact implementation versus §4.4 and Appendix B | `ValueBarrier.lean`, `Transcript.lean` | New limitation for deterministic value access. `same_transcript` and `no_value_decider` allow unbounded internal computation and adaptivity. They assume only that each run halts after finitely many point evaluations. The counterexample concerns exact decisions. |
| Independent coordinate checks | `checks/Fidelity.lean` | `transfer_bound` states the bound for the directly defined stable predicate. `transfer_sharp` gives the exact dense length with an existential economy and backend for every n ≥ 1. `raw3_matches` checks the expanded utility formula. `raw3_fails` checks failure of stability and absence of blocks if either partner plays zero. `raw3_optimizer` derives the optimizer directly from positive drop amounts using the scalar max inequality. |

The rest of this map describes the earlier proof layers still in the package. Its 3n+1 and 5n+2 counts concern different interfaces.

## Second checkpoint additions

[CORRECTIONS.md](CORRECTIONS.md) supplies the line-by-line corrections for the numbered results below. `core_path_iff` reduces the topological condition to a path from a to zero. `edge_result`, `below_edge` and `zero_endpoint` check caps and arbitrarily close profiles. `capped_local_iff` treats smooth ambient extensions at any feasible profile, including vanishing spillover derivatives. The interior construction below needs derivatives of the original economy at the tested point only. The cap argument uses `blend` and global differentiability. `radial_positive_certified` extends radial sufficiency to positive profiles at upper caps.

`budget_iff`, `budget_local_iff` and `budget_certificate` distinguish the explicit balanced budget interpretation from the external premise in Theorems 15–16. `three_no_budget` and `three_certified` separate them at the upper corner. `bad_program3`, `bad_program4` and `unsafe_first_hit` give the additional unsafe-deletion result. The section below titled Exact oracle scope describes only the earlier tester. The instrumented algorithms and cost models appear in [ORACLE.md](ORACLE.md). The independent specification now includes `independent_cap`, `independent_affine`, `independent_direction`, `capped_first_order` and `finite_machine`.

## Model and main results

| Source | Formal counterpart | Status |
| --- | --- | --- |
| §2.1 and §2.2, pp. 5–6, lines 213–269 | `Model.lean`, `Vec`, `Box`, `Economy` | Arbitrary finite agent type, nonempty where needed. Actions and utilities in the real unit cube. Utility is a total function used on that cube with an explicit range proof, continuity there, componentwise concavity, and strict gains from a weakly larger profile with a changed coordinate and unchanged own action. The ambient extension outside the cube is irrelevant to the basic theorems. |
| Definition 4, p. 6 | `Pareto`, `WeakPareto` | The printed ordering is the strict part of the product order, so a Pareto improvement allows ties and requires at least one gain. The weaker efficiency test excludes simultaneous strict gain. Lean's vector `<` denotes the first ordering. `Positive` expresses componentwise strict positivity. |
| Definitions 5–6, p. 6 | `Supported`, `Blocks`, `Core`, `IR` | The coalition must be nonempty. Outsiders play zero. Every member must gain strictly, even members contributing zero. Individual rationality forbids all singleton deviations. |
| Definition 7, p. 6 | `Projection.lean`, `restrict`, `pad`, `project` | Coordinates indexed by a finite subtype. Both maps, the fully validated projected economy and relations to the full target utility are constructed. |
| Definition 8, p. 7 | `D` | Weak coordinatewise utility domination, with feasibility. Includes the reference point whenever feasible. |
| Theorems 1 and 9, pp. 3 and 7 | `theorem9_counterexample`, `theorem9_reverse`, `theorem9_weak`, `theorem9` | Closed-cube equivalence as printed is false. Sufficiency is proved on the whole cube. The equivalence with weak efficiency is proved on the whole cube. Both directions with printed efficiency are proved for every feasible a with aᵢ < 1 for all i. |
| Theorems 2 and 16, pp. 3 and 10 | `HasJet.core`, `local_iff`, `theorem16` | Interior first-order interpretation proved. The named Lindahl equivalence uses precisely the pointwise Theorem 15 implication in both directions. |
| Theorems 3 and 17, pp. 4 and 10 | `Oracle`, `exactOracle`, `step`, `loop`, `tester`, `theorem17` | Repaired exact convex-oracle decision procedure for every nonempty finite economy and every feasible a. Any solver meeting the specified contract works. The call count is at most 3n+1. The separate finite primal–dual tester `theorem17_finite` has at most 5n+2 requests and 14n+9 instructions under the explicit [controller contract](ORACLE.md). The later batch protocol has a sharp cubic dense response length. A general additional linear-time bound with those replies fully copied does not follow. |
| Theorem 15, p. 9, lines 529–533 | `theorem16` argument `theorem15` | The paper cites M. Elliot and B. Golub, *A network approach to public goods*, EC 2013, reference [15] on p. 13. The assumption at the tested economy and outcome is precisely Lindahl E a ↔ ∀ i, Lᵢ(a)=0. The paper supplies no market definition in this section. No verification of [15], its market hypotheses or its extension to the closed cube is claimed. The premise is a theorem argument, never an axiom. |

### Why the distinction in Theorem 9 matters

For utilities (x₂,x₁), actions (0,1) are stable and actions (1,1) are a Pareto improvement. The first agent cannot gain from any deviation. Excluding this agent forces x₁ to zero, removing the other agent's opportunity to gain. This refutes the theorem itself on the stated domain. It also defeats the inference from absence of a grand deviation to Pareto efficiency on p. 7. The spillovers are strictly positive. The same swap economy also exposes the literal first branch of Claim 1. Set a = (0,1) and a′ = (0,0). Both profiles and utilities have the required weak ordering with one strict component. No feasible a″ can lie strictly below a in both actions because a₁ is already zero. This last observation follows directly from the coordinates and is not a separate named Lean theorem.

### Meaning of local information

`HasJet` is equality of ordinary Fréchet derivatives component by component. `Certified` requires stability in the given economy and in every globally differentiable admissible economy with the same utility vector and derivative at a. The solver does not equate arbitrary access to a neighborhood, higher derivatives or an unspecified oracle with this information. `Independent.radial_limit` identifies the Jacobian test with the paper's one-sided derivative. The original economy only needs derivatives at a.

A bare affine tangent can leave the output cube. The formal completion uses increments t and headroom d = 1 − uᵢ(a). It leaves t ≤ 0 unchanged and replaces positive t by dt/(d+t). This concave increasing function has derivative 1 at zero. At a saturated utility the entire derivative vanishes, so positive auxiliary headroom is harmless. The completion preserves externalities, range, differentiability and the observed data. A negative radial component then gives a singleton deviation to zero. If all components are nonnegative with at least one positive, a small radial increase gives a Pareto improvement in the completion. For the converse, the upper tangent bound along the ray to zero and a maximum-ratio comparison give a certificate valid for all compatible economies.

`radial_at_zero_insufficient` uses one agent and utility x to refute sufficiency of the radial test at zero. This concerns the radial characterization on the model as written. It does not refute the cited equilibrium theorem in its own setting.

## Supporting results

| Source | Lean result and interpretation |
| --- | --- |
| Claim 1, pp. 7–8 | `raise_one` and `interior_pareto` prove the implication needed for uncapped reference profiles. Interpolate before raising a coordinate. The printed comparison changes which profile is varied, and a coordinate may be capped. The core counterexample refutes the unrestricted efficiency inference. |
| Lemma 10, p. 7 | `lemma10` proves strict product-order containment of any deviation even assuming only weak efficiency. The witness when containment fails is the coordinatewise maximum. |
| Lemma 11, p. 8 | `Blocks.strict` and `lemma11` prove transport along a path with dominated feasible points. The path image is preconnected. The open region where all coalition actions are strictly above the deviating actions and the open region where some is below are disjoint and cover it. The conclusion also holds for zero contributors. |
| Lemmas 12 and 24, pp. 8 and 15–16 | `du_limit`, `du_scale`, `du_concave`, `du_add`, `du_coop`, `down_coop`, `Cooperative.alternative`, `lemma12` prove existence and pairwise incompatibility of the three categories for 0 < aᵢ < 1, including nonsmooth utilities. In the appendix the missing upper bound is restored. One cannot form arbitrary forward directions at action 1. |
| Lemmas 13 and 25 and Definition 14, pp. 9 and 16 | `Up`, `Middle`, `Down`, `improvement`, `claim5`, `lemma13` identify the middle category exactly with efficiency at interior points. Directions denoted by w for the downward test enter as −w. No claim is made about the informal gradient-following discussion. |
| Claim 2, p. 14 | `du_limit` obtains the finite one-sided slope at an interior point from convex analysis of a line restriction. `du_concave` proves concavity in direction, `du_cont` continuity, `du_upper` the supporting inequality. No independent real-analysis premise from [24] is used. |
| Claim 3, p. 14 | `PublicGoods.claim3` in Appendix.lean uses a finite concave function on all of real coordinate space and compares **two points in the bounded set D**. L905–906 literally quantify over the whole space. The global reading is false even for −x². See C20. |
| Lemma 22, p. 14 | Sperner's lemma is bypassed. No coloring result is assumed or independently formalized. The compact optimization proof in `Cooperative.lean` replaces it for both signs. |
| Lemma 23, p. 14 | `lemma23` proves the nested nonempty closed bounded intersection statement indexed by natural numbers. The construction also uses direct compact intersection arguments. |
| Claim 4, p. 15 | `claim4` rules out nonpositive utility derivatives in the same strict orthant as a weak improvement with a strict coordinate. The proof uses extrema of positive coordinate ratios and handles scalar multiples. |
| Claim 5, p. 16 | The needed implication is split across `interior_pareto`, `du_upper`, `claim5` and `lemma13`. A positive directional gain in a feasible difference produces a strict upward or downward witness. This replaces the printed intermediate comparison. |
| Claim 6, p. 17 | `claim6` proves equality for every positive contributor at any point minimal within its path component. It constructs a unilateral segment using continuity. |
| Lemma 26, p. 17 | `Core.relaxed`, `Core.slice`, `Core.chain`, `Core.monotone_path`, `lemma26` give a full-cube proof. It avoids the unsupported assertion in footnote 7 that continuity makes path components closed. |

### Construction of the paths

Given a dominated x, choose any desired total production r between zero and the total at x. Minimize total production below x subject to total at least r and a uniform positive relaxation of every utility upper bound. If the minimum exceeded r, any positive contributor with slack could reduce her action. All other agents would benefit less from her action. Hence every positive contributor would have to be at the relaxed upper bound, producing a strict coalition deviation. Compactness removes the relaxation. Solve these slices from highest to lowest on any finite list of parameters. Compactness in a product of compact boxes gives an entire monotone family satisfying the exact totals. Each coordinate difference is bounded by the total difference, giving continuity and the prescribed endpoints. This establishes more than abstract path existence.

### Interior trichotomy

For a continuous map g vanishing at zero with strict externalities, maximize total coordinates on the unit cube subject to gᵢ ≥ −e. If the maximizer is uncapped, a nonnegative component could be increased slightly while improving all others. Thus all components are negative, and no input coordinate can be zero. Otherwise take the compact intersection as e decreases, retaining a saturated coordinate. A nonzero nonnegative value can be made strictly positive by first perturbing a slack coordinate and then any zeros. An all-zero value already requires a strictly positive input. Apply this to d(v) and −d(−v). Superadditivity implies d(v)+d(−v) ≤ 0. Ratio comparison supplies exclusivity.

## The tester and the appendix on approximation

| Source | Lean result and interpretation |
| --- | --- |
| Programs 1 and 2, pp. 10–11 | Replaced by one full-cube max–min query. The negative program as printed is infeasible, proved in `no_program_two_or_four`. The pseudocode also tests the first output twice. Closed-cube weak efficiency is what the elimination proof needs. |
| Program 3 and Lemma 18, p. 11 | `gain`, `gain_concave`, `program3`, `Opt.improve`, `lemma18`. The target t is the original utility restricted to active agents. The maximization domain is bounded by the restricted original actions. If the gain is nonpositive, every utility is at most t and no point below the optimizer strictly improves every utility. Raising a slack coordinate works when below its action cap. At that cap externalities bound its utility directly. Unrestricted Pareto efficiency of every optimizer is not needed and is false in general. For the swap economy with cap (0,1), the cap itself attains optimum zero and is Pareto dominated on the full cube. |
| Lemma 19, p. 11 | `lemma19` proves every possible positive-support deviation is below the optimizer by taking coordinatewise maxima. Equality is unneeded. Zero profiles get a separate initial check. |
| Program 4 and Lemma 20, pp. 11–12 | The printed program is infeasible. `two_pareto`, `two_program3`, `shift_limit`, `lemma20_normalized_failure` show that changing the sum to −1 still does not imply Lemma 20. At (1,1), utilities are ((1−x₁+x₂)/2,(x₁+2x₂)/3). The optimizer (−1,0) gives directional gains (1/2,−1/3). The second component upper-bounds the minimum by −1/3 for any feasible direction. This disproves a proposed sign repair, not the existence of an algorithm. The replacement `lemma20` applies only to the new linear program. |
| Lemma 21 and Algorithm 1, p. 12 | `lp_segment`, `lemma21`, `after_delete`, `none_left`, `loop`, `tester`. Use a saturated reduction coordinate. This avoids division by zero and the incorrect ordering that can result from minimizing a ratio with negative denominator. The invariant restricts the support of the actions. It does not require that zero contributors be absent from every deviating coalition. |
| §4.4 and Appendix B, pp. 12, 17–18 | `Approx.lean`, `Far`, `CostBound`, `cover_step`, `down_sum`, `sweep`, `approximate`. The domain already is bounded in §2.2. The replacement uses an explicit finite, positive one-sided gain bound K and ε>0. There is no dependence on the unnormalized maximum over directions appearing on p. 18. No empirical, center-of-gravity, randomized or logarithmic-accuracy runtime assertion from [4], [6] or [27] is transferred. |

### Exact oracle scope

`Oracle.solve` accepts a convex set, a concave real objective and proofs of convexity and attainment. Its result may be any exact maximizer. The choice-based `exactOracle` establishes a mathematical implementation. No assumption contains the desired verdict or a safe deletion. The following three query types occur.

1. Maximize the minimum gain over a coordinate box. The first call uses the full cube. Subsequent calls use the active projected economy. If a maximum has a zero action and its gain is nonpositive, that agent is safely removable immediately.
2. At a strictly positive unsuccessful maximizer x, solve the convex feasibility problem `Prices` with constant objective. For a matrix Y with independent rows yᵢ in [0,x], form a matrix M with diagonal uᵢ(yᵢ)−uᵢ(x) and off-diagonal entries yⱼⱼ−yᵢⱼ. A separating linear functional p is positive on strictly positive matrices and satisfies p(M) ≤ 0 for every such Y. The open strict lower image is convex and excludes zero, since otherwise diagonal choices would yield a simultaneous strict improvement. Geometric Hahn–Banach in mathlib yields the price. The constraints are universally indexed over real matrices. Solving this problem for arbitrary black-box u is an explicit part of the exact oracle contract.
3. Maximize total reduction v with 0 ≤ v ≤ x. Require vᵢ=0 if p has zero weight on the ith diagonal. Require p(flowᵢ(v)) ≥ 0, where the flow adds vⱼ along row i and subtracts vᵢ down column i. These linear forms sum to zero. With a small negative relaxation of their lower bounds, a mass maximizer must touch a cap. Otherwise every positive-price coordinate has a tight negative constraint while the other flows have zero price. This contradicts the zero sum. Compactness and scaling prove every exact optimizer touches a cap. A single-row variation in the price constraints proves domination along the entire reduction segment. Lemma 11 now excludes the saturated coordinate from any positive deviation support.

`Reply` charges one call in either early-return branch and three for the price-and-reduction branch. `Run` adds the costs and proves the bound by deletion. These are explicit branch charges attached to the formal algorithm, not an external instrumented timing trace. The budget omits arithmetic, extracting active indices, representation and solver work. A literal implementation that scans for indices can take quadratic total scan time. A real-RAM or bit-level simulation is outside the checked scope.

### Approximate decision

Start every action at 1 on a k-step grid, k = ⌈K/ε⌉. Choose any positive contributor who is not above her reference utility and lower her by one grid unit. If none exists and someone is active, all active contributors strictly gain and form a deviation. If all actions reach zero, no ε-deviation exists. Throughout, every ε-deviation stays below the grid profile and its coalition stays among positive grid coordinates. Crossing a deviating action would make the chosen agent's gain at most K/k ≤ ε by the cost bound and externalities. Each step decreases the sum of integer grid levels by one. The proved round bound includes the final decision. It does not count scalar operations per round.

## Fidelity limits

The separate `checks/Fidelity.lean` states the model on Fin n using explicit coordinate comparisons and the single-weight concavity formula. It constructs an economy from those hypotheses. It uses finite coalitions, a failed-gain participant, and explicit continuous unit-interval paths as an independent specification. It proves the two corrected characterizations, correctness and query bound of the tester, the radial limit interpretation of certification and the gap guarantee. The formal restatement shares the project proofs. A separate agent reviewed the source and mathematical scope for the [author packet](AUTHOR-REVIEW.md). No human review is implied. The interpretive choice of first-order data, the strength of the oracle, and the comparison with the printed text remain matters for mathematical review.
