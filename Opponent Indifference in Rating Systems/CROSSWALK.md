# Bodwin–Zhang, arXiv 2209.03950v3 only

[Versioned PDF](https://arxiv.org/pdf/2209.03950v3) and [formula view](https://arxiv.org/html/2209.03950v3). Numbers at left are lines in the 1,002-line PDF extraction identified in [the verification record](VERIFICATION.md). Page numbers follow print, cover = 0. The file and line index in [DECLARATIONS.md](DECLARATIONS.md) locates each Lean witness. The table distinguishes the paper’s assertions from mathematical interpretations of its informal examples. D, L, T and C denote definition, lemma, theorem and corollary. “Base” means the deployed Lean archive. “Add” identifies claims added after the original archive. “Fix” flags a literal error or extra condition, including errors in proof steps even when the theorem survives. Names are relative to OpponentIndifference.System unless qualified. Write d = σ − 1/2 and u = x*. Read claims about separability on an interval as restricted to that interval.

| PDF lines | Claim or step | Disposition and Lean witness |
|---|---|---|
| 0–25,70–79 | Expressive failure, relaxed existence, strong characterization | T1, viable, T3 below. Last claim needs the same correction as T3. |
| 26–69,80–98 | One real rating, no history, one zero-sum transfer, true ratings drive probability | Model assumptions. Historical uses [1–3,5–14,17–20,26], 200-point convention and incentive motivations are context. Translation invariance is optional, D14. |
| 99–122 | D1 joint continuity, orders, probability, complement, positive combined adjustment, fairness, gain | Base System, gain, Paper.gamma. Draw scores are a proposed alternative [15]. Add score_split for the arithmetic of footnote 2. |
| 123–143 | Fairness iff K representation, recovery, uniqueness, scale freedom, D2 | Base fair_iff, adjust, recover, unique_skill, kc, kp, make, make_K. Add rescale_skill and arbitrary_flat. Uniqueness is conditional on existence of a valid skill. Fix an unrestricted existence reading via invalid_adjustment. Use proportionality even at zero. |
| 144–160 | Footnote 3 winner takes pot | Fix swapped net payouts, pot_accounting. Symmetry of total already kc. [9,12,21] practice and naming are background. |
| 148–177 | Logistic Elo, clipping, historical cap, D3, original flat tails | Base Sonas, Paper.linearThrough, capped_sonas. Add logistic_cap and flat_tail_band. A specific 96% ceiling requires a scale assumption. [20–22] fits and figures are empirical. |
| 178–206,221–229,234–240 | Volatility, opponent selection, daily variation, chess examples | Context, evidence or cited claims [4,8,12,25]. No theorem on multi-game behavior or an actual population. |
| 207–209 | Correctly rated opponent maximizing absolute Elo gain | Add elo_midpoint and clipped_midpoint. Stake fixed across choices. Add varying_stake to disprove extension to arbitrary pair-dependent K. |
| 210–220,230–234 | D4 and nontrivial existence | Base OI univ, Paper.independent, global_example via L9. |
| 241–248 | D5 increasing infinite chain, uniform p > 1/2. T1 | Base FullScale, Paper.scale, Paper.theorem1, theorem4. |
| 249–256 | Finite 3/4 chain, spread 600 with 400 calibration | Base three_ratings. Approved correction. Approved.whole_line rules out the global rule. Approved.realized_interval gives < 1,200 and the affine bound ≤ 800. Approved.sharp_affine realizes 800 and refutes 600. Spread.interval_bound and Spread.sharp check the open interval and optimality. Spread.earlier_step separates the 200-point alternative. Theorem 4 stands. |
| 257–284 | D6 two close pairs, immunity in the covered comparison | Base POI, Paper.partialOI, Paper.close_iff, lemma16. No requirement on x versus u. |
| 285–290 | D7 monotone global witness, D8 one constant on close pairs, T2 | Base PSep, PK, Paper.separated_iff, Paper.k_iff, Paper.theorem2. Nontriviality retained. |
| 291–294,323–324 | Existence for each P, Sonas example with full scale | Base viable, Sonas.full. Fix footnote 7 for fixed clipped curve via flat_tail_band. Quantifiers ∀P ∃system and ∃system ∀P must be distinguished. |
| 295–320 | D9 same offset for both opponents, δ=0 implication, T3, global consequence | Base PS, PS.oi, Paper.strong_iff, corollary1. Fix via Paper.printed_theorem3_false, Paper.even_nontrivial_converse_false and Paper.corrected_theorem3. See C2. |
| 321–352 | Prior applications, ranking, elicitation | Explicitly external [3,10,11,16,23,24,26]. |
| 353–364 | Model changes, display rating, joint goals | Open questions 1–3. No affirmative answer asserted. |
| 365–378 | D10 and D11 | Base Trivial, tie_iff, Paper.trivial_iff and parameter S. All ratings including y+δ lie in S. δ itself is unrestricted. |
| 379–416 | L1 substitute updates, symmetry, complement, cancel | Base adjust, kc, draw, lemma1. |
| 417–436 | L2 compare two gains and cancel positive K | Base OI.eq, OI.lemma2. Nontriviality unneeded. |
| 437–443 | L3 a universal tie forces triviality | Base OI.lemma3 via L2 and sym. |
| 444–455 | L4 compare diagonal and other opponent, cancel nonzero gap | Base OI.lemma4. |
| 456–478 | L5 tie witness, two comparisons, equal constants, symmetry | Base OI.row, OI.lemma5. Add stake_algebra for the printed two-product step with positive stakes and nonzero difference. |
| 479–481 | Trivial curve leaves K free and gain zero | Base Trivial.zero and flat_counterexample. Add arbitrary_flat for every positive symmetric K. L3 and L5 need the hypothesis. L2 and L4 hold without it. |
| 482–506 | L6 centered cocycle | Base OI.lemma6, separate trivial case, otherwise cancel common positive stake. |
| 507–530 | D12 bounded range, translation both ways, L7 | Base Bis, Sep, Bis.bounded, Bis.extend_range, Bis.lemma7. Add Bis.translate. |
| 531–538 | L8 reference-point bisector, continuity of all | Base OI.lemma8 and Bis.continuous, including empty S. |
| 539–556 | L9 cancellation and example | Base lemma9, bounded_bis, global_example. |
| 557–613 | T4 induction (1), rearrangement and 3/4 evaluation | Base finite_chain, length_bound, three_ratings, theorem4. n steps mean n+1 ratings. Proof plan’s equality is replaced by D5’s ≥ throughout, including p=1. |
| 614–632 | D13 and implication for full scale | Base Strong, Strong.oi followed by theorem4. |
| 633–679 | D14, T5, compare two equal-offset gains, cancel, apply L6 | Base TI, Strong.shift, theorem5. Fix miscopied first argument in the rearranged line via shift_identity and shift_typo. |
| 680–701 | T6 translation and normalization, (2),(3), additivity | Base theorem6 via Strong.mid, OpponentIndifference.maximum, onSegment, affine. Fix missing 1/2 via centered_add and profile_zero. A bounded interval can be centered at its midpoint. The direct argument also covers rays. |
| 702–707 | C1 bounded linear slope vanishes | Base corollary1 evaluates at reciprocal of a hypothesized nonzero slope. |
| 708–719,731–736 | D15 strict endpoint test, T7, footnote 9 | Base LocalOI, box, widen, envelope, theorem7, lemma16. |
| 720–724 | L10 neighborhoods | Base cover, lemma10. Add larger_radius for symmetric choice. |
| 725–766 | L11 glue at zero, uniqueness, finite reach, both directions | Fix largest radius via larger_radius. The next-step assertion lacks a progress bound. Base chain, charts, Chart.patch, Chart.unique, Chart.normalize, primitive, PBis.mono, PBis.cont, lemma11 give finite coverage for every compact segment and consistency for every close pair. |
| 767–779 | L12 trivial interval endpoints, enlargement, nontrivial subcase | Base lemma12 via flat, LocalOI.witness and LocalOI.row. Add flat_enlargement to check the paper’s separate endpoint argument for A < B. |
| 780–788 | T7 constant diagonal and off-diagonal, converse | Base LocalOI.constant uses subdivision, sufficient gives converse. Add diagonal_derivative to check differentiability without assuming continuity of α. |
| 789–805 | L13 constant times slope times (u−x−δ) | Base lemma13. Evaluate the linear extension at δ, which can lie outside the interval. |
| 806–813,844–846 | D16, T8 and footnote 10 | Base LocalS, theorem8, lemma17. Reversed or empty intervals are vacuous. No continuity of α needed. |
| 814–836 | T8 continuous bisector, common slope, positive interval, translate by ε, converse | Base LocalS.linear, slope_pos, linearStrong. Add endpoint_slope, PBis.on_oi, common_slope, overlap_step and positive_interval. Existence of c is justified after establishing common slope independently. |
| 837–842 | D17 | Base PTI, linearTI with globally probability-valued extension. |
| 843–853 | L14 threshold, translation, interior, boundary | Base Sonas.endpoint, Sonas.band, linearTI. Fix reverse via plateau_counterexample, Paper.printed_lemma14_false, toSonas and lemma14. Add plateau_interior for the failed strict interior step. |
| 854–856 | C2 | Base flat_counterexample and short_radius_counterexample disprove opposite directions. Base corollary2, corollary2_nontrivial, matched_range, sonas_some_threshold separate fixed P from an existential threshold. |
| 857–917 | Acknowledgments and bibliography | No further assertion to formalize. |
| 918–961 | L15 continuous local Cauchy and propositions 1–3 | Base OpponentIndifference.lemma15 via midpoint argument. Add cauchy_scales for all real factors, hence integer and rational casts. Sums must remain in the interval. Rational approximants eventually lie there by openness. |
| 962–978 | L16 D6 iff D15 | Base POI.localOI via box, theorem7, sufficient, lemma16. Base Trivial.zero handles the omitted trivial branch. |
| 979–1001 | L17 D9 iff D16 | Base PS.localS, theorem8, linearStrong, lemma17. Correct both D6 references to D9. Trivial case again uses zero gain. |
