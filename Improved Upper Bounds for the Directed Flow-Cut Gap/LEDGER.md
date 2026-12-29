# Directed flow–cut gap • annotated v3 ledger

This ledger tracks [arXiv 2604.03412v3](https://arxiv.org/pdf/2604.03412v3), 9 July 2026. L refers to the zero-based numbered reader in source-pin.txt. The table gives proof entry points and the scope of each conclusion. The main bounds and Algorithm 2 remain unchanged. The results here use the corrections detailed below, including a different weight parameter in Corollary 7. Several printed proof steps are false. This is a verification of the corrected scope.

Read a location as a source file followed by declaration names. All names refer to this package. Mathematical deductions outside Lean are identified below.

| No. | Source | Lean entry points | Scope |
| --- | --- | --- | --- |
| 1 | L109–118 | Directed/Main.lean vertex_gap edge_gap • Outer/Main.lean vertex_run edge_run | Both settings, n^(1/3) up to subpolynomial loss. Deterministic validity on every tape and high-probability cost. |
| 2 | L120–125, L253–313 | Directed/Main.lean vertex_gap edge_gap • Directed/Size.lean subpolynomial | Same with √W. For a chosen minimum fractional cut, W is the sum of its weights. The rounding estimate also takes arbitrary feasible weights. |
| 3 | L134–137 | Source/Final.lean reduce_exponent | For real c ≥ 0 the order exponent is c/(1+c). See 32. |
| 4 | L150–153 | Source/Final.lean generalize_uniform • Directed/Unit.lean reduce_unit | Generalization from uniform unit costs by 28 and 29. See dyadic interpretation below. |
| 5 | L158–159 | Directed/Dyadic.lean to_vertex • Directed/Split.lean reverse | Both directions, including labelled parallel arcs. See 30 and 31. |
| 6 | L165–178 | Outer/Main.lean vertex_app edge_app • Outer/Final.lean polynomial | Approximation versus every feasible integral solution. Polynomial implementation uses the supplemental exact rational LP theorem. |
| 7 | L182–195 | Threshold.lean integrate harmonic_le • Harmonic.lean harmonicThreshold roundAt harmonic_subpoly corollary7 | Corrected directed edge sparsity for unit demands, with the threshold optimum W_D. Both terms include the harmonic loss. |
| 8 | L196–223 | Weak/Graph.lean vertexLDD edgeLDD | Exact finite distribution with W normalized by Δ > 0. See 33. |
| 9 | L320–357 | Source/Algorithm.lean lemma9 subpoly | Always valid. Failure ≤ n^(−C) for squared size above (n/L)³H², every natural C. For every fixed k eventually H^k ≤ n. |
| 10 | L364–489 | Source/Algorithm.lean lemma9 | Cited [19] and motivational sketch. No independent certification of Algorithm 1. The subpolynomial loss in 9 must not be dropped to infer a literal constant here. |
| 11 | L545–554 | Endpoint.lean lemma11 closed_cut | Path crossing with closed levels, including boundary values. |
| 12 | L555–561 | Endpoint.lean lemma12 | Correct integral cut, with internal-vertex convention. |
| 13 | L567–639 | Weak/Epochs.lean lemma13 | Every history, including switches. The asymptotic use is in Source/Main.lean joint every_round. |
| 14 | L640–658 | Weak/Charge.lean lemma14 | Expected extra charge through a stopped prefix ≤ i M_entry / p_entry at a fixed entry with p_entry > 0. |
| 15 | L661–697, L787–809 | Weak/Duration.lean lemma15_obstruction • Weak/Extension.lean extension • Repair/Phase.lean phase15 | Printed entry-mass duration false. Current-mass replacement below. Lemma 9 uses direct drift. |
| 16 | L700–776 | Directed/TieEpoch.lean current • Repair/All.lean simultaneous | Joint survival and continuation probability. Uniform sampling conditional on a future duration is unjustified. |
| 17 | L778–785 | Accepted.lean lemma17 zero_epoch zero_prefix no_hit | Approved positive-current-mass active pair. Zero mass accounted for separately, including empty active sets. |
| 18 | L813–830, L1294 | Accepted.lean restored endpoints lemma18 • Source/Records.lean recordPack | Approved underlying route in G ∖ (X ∖ {s,t}). Every witness point remains outside X and internal. |
| 19 | L851–925 | Weak/Base.lean constant19 lemma19 • Source/Base.lean base_count | Nonempty family required. Literal constant need not hold. Enlarge λ by a constant, using the last quarter as spine. |
| 20 | L926–968 | Weak/Shortcuts.lean lemma20 | Two-hop shortcuts including reverse reachability where available. A loop can pad one hop. |
| 21 | L986–997 | Source/Many.lean lemma21 | Each shortcut pays at most twice its value on legal deletions. |
| 22 | L998–1025 | Source/Many.lean lemma22 | After k > 0 deletions some shortcut of value v satisfies kτ ≤ 2 card(S) v. |
| 23 | L1026–1083, L1197–1285 | Source/Canonical.lean lemma23 | Sum over distinct demand labels at a stop, using the first hit and legal first hops. |
| 24 | L1086–1094 | Weak/Shortcuts.lean lemma24 total24 | Positive-part triangle inequality per demand and in total. |
| 25 | L1095–1196 | Source/Prefix.lean lemma25 | Fixed quarters. Count s incidences with s−1 gaps. Keep the additive spacing term for nonintegral thresholds. |
| 26 | L1286–1441 | Directed/Thin.lean long_subsequence • Source/Records.lean recordPack | Pay for first-pass skips and retain a spare point before truncation. This replaces the printed greedy construction in the analysis. |
| 27 | L1442–1530 | Source/System.lean lemma27 lemma18 | Reprice by upper bounding retained length, using the current gate. A lower bound alone at L1505 cannot do this. |
| 28 | L1588–1725 | Directed/Uniform.lean reduce_uniform | Series copies, floor plus one for nonempty chains. Order ≤ 2n and weight ≤ 2W. |
| 29 | L1727–1908 | Directed/Unit.lean reduce_unit | Shortcut expensive interiors while retaining demand endpoints. Order ≤ n(2n+1), weight ≤ 4W. Literal contraction can erase endpoints. |
| 30 | L1910–2158 | Directed/Dyadic.lean to_vertex | Shared dyadic tail ports give O(n log n) vertices, total weight ≤ 4W. |
| 31 | L2159–2184 | Directed/Split.lean reverse | Split vertices, order 2n, preserving weight. |
| 32 | L2188–2265 | Directed/Heavy.lean self_reduce • Source/Final.lean reduce_exponent both | Heavy bill factor 4r. Small-order envelopes and dyadic substitution retain the claimed exponent. |
| 33 | L2266–2372 | Weak/Graph.lean iff_loss • Weak/Produce.lean schedule vertices_spec edges_spec • Repair/Update.lean obstruction | Exact existence by finite duality. The printed price update fails. A scaled construction works with the qualifications below. |

## Proof conventions and scope

L253–313 uses the cut/flow product inequality. A quotient needs positive denominator. Below total weight one, no reachable far pair needs cutting. A path with no chargeable resource makes a unit demand infeasible. Unreachable demands impose no row. Integer ceilings affect nonzero gap bounds by at most one. At n=0 use the empty solution where applicable. For 9, 1 ≤ L ≤ n and the small orders 1 and 2 admit the all-vertex fallback. Algorithm 2 samples the pair and level afresh. Policy decisions can use past history and any legal optimum. Different ties may change the output law. The rational implementation uses an integer threshold for the same unweighted far pairs, finite levels of the continuous law, independent repeats, and a valid all-vertex fallback on bit exhaustion. Its guarantee does not assert that the capped algorithm has the uncapped single-run distribution.

The definitions at L537, L700 and L847 are active mass, positive-part label gain and ordered quarters. At a continuing gate take active set U, remaining P, feasible weights of cap B, optimum y of cap 4B, M ≤ ρ M(y), ρ ≥ 0, A ≥ 1, 0 ≤ B ≤ A/L and 32A ≤ L. Each record has 4h points, with L ≤ 32A(4h−1) and 4h−1 ≤ L. A single simple underlying route has active interior. Distances rise by ≥ 1/L and end below one. For each demand records are disjoint. The combined labelled count N satisfies M ≤ 8ρAN. At positive mass only, N > 0 so the base selection is defined. For L ≤ n ≤ L³ the active reachable gain v satisfies M²L³ ≤ n³(Fv)². Source/Main.lean proves the joint eventual bounds controlling F and H. See [PATHS.md](PATHS.md) for the two positive-probability obstructions and the separate zero-mass proof. No algorithmic early exit is assumed.

At fixed history, 16 controls all pairs and prefixes jointly, without conditioning on subsequent continuation. A union over at most n²+1 possible entry times costs a polynomial factor absorbed by increasing C. This last union is a paper deduction. For 15, at a continuing prefix of length j from entry mass M₀ with p demands, the approved replacement gives j M_current ≤ 4 F t p and either 2 M_current < M₀ or j M₀ ≤ 8 F t p. Here t = (floor(log₂ n)+1)(C+4), and F is the phase factor of Repair/Phase.lean under its stated large-L hypotheses. This F is separate from the gain multiplier. The failure is ≤ n^(−C) at a fixed entry. No bound on the length of a zero-mass tail follows.

For 3, 4 and 32 use 2^ceil(ct) at W ≤ 2^t. Taking the least natural t when W ≥ 1 costs at most 2^(c+1) relative to W^c. This is the ordinary real-power reading of the formal dyadic statements. Taking an upper envelope over smaller orders and constant polynomial graph inflation preserves the eventual power bounds. Negative exponents would have an impossible premise already on disjoint unit-weight directed two-edge chains with endpoint demands, whose ratio is at least 1/3 while W grows.

## Corollary 7 • corrected statement and proof

Let P be a nonempty set of ordered unit demands on a finite directed graph with n vertices and nonnegative edge costs c. Take an optimal normalized fractional sparsest-cut solution (w,d). Thus w and d are nonnegative, Σ dₚ = 1, and every p-path has w-length at least dₚ. The objective is c · w. Put Hₘ = Σᵢ₌₁ᵐ 1/i. Choose any τ > 0 satisfying

    D = {p ∈ P | dₚ ≥ τ},     τ |D| ≥ 1/H_|P|.

Let W_D = Σₑ uₑ for any minimum-cost fractional multicut u of D, with the same edge costs. The corrected sparsest-cut gap is at most

    n^{o(1)} min(n^{1/3}, √W_D).

Here is the finite proof. In decreasing order of dₚ, the ith value is bounded by maxₜ t |{p ∈ P | dₚ ≥ t}| divided by i. Sum and use normalization. The theorem integrate in Threshold.lean, proves this inequality by deleting minima, including ties. Harmonic.lean chooses a maximizing observed value. The scaled vector w/τ covers D. Thus c · u ≤ (c · w)/τ, with existence certified by finite LP duality. Apply the ordinary edge theorem to D and u. A cheapest integral multicut X of D separates a set S of original demands containing D, so

    c(X)/|S| ≤ c(X)/|D|
             ≤ (c · w) H_|P| slack(n) min(n^{1/3}, √W_D).

The Lean theorem roundAt proves this for every qualifying τ, even at zero bill. It suffices that (w,d) be feasible. The theorem corollary7 selects a threshold and divides only by positive bill. Both quantify over every pair of nonnegative upper roots r ≥ 1, s ≥ 0 with n ≤ r³ and W_D ≤ s², so taking the exact roots gives the displayed result. The premise Σ dₚ = 1 forces n ≥ 1. A minimizing fractional multicut need not be unique. The same X works for all its choices. The minimum integral sparsity is at most the exhibited sparsity. Since |P| ≤ n², harmonic_subpoly gives (H_|P| slack(n))^k ≤ n whenever n > 2^((1544k+1)²), for every natural k.

### What changes at L187–195

The logarithmic comparison in Agarwal, Alon and Charikar [1], [§7](https://www.math.tau.ac.il/~nogaa/PDFS/aac.pdf), does not identify optimum masses of different demand systems. The LP interpretation via maximum concurrent flow uses standard, external duality. The threshold argument above starts from the normalized sparse LP and needs no assumption about preservation of optimal weight.

Keep W_P for the weight W of a minimum-cost fractional multicut of **all** demands as in L120–123. Preserving edge prices does not preserve this optimum mass. For example, take m branches s → vᵢ → a → b of costs 1, 2, 3m with the last arc shared, and P = {(s,b),(a,b)}. The latter pair forces weight one on a → b in a full optimum, so W_P = 1. The normalized sparse optimum puts one on each s → vᵢ with d = (1,0). Indeed if z is the last length then the bill is at least 3mz + m max(0,1−2z), strictly above m when z > 0. The only qualifying set D consists of (s,b), with W_D = m. This example illustrates the failure of mass transfer alone. The corrected corollary makes no full-demand sparsity claim.

No other numbered result depends on Corollary 7. The abstract, Table 1 and Theorems 1–5 concern ordinary flow and multicut. Corollary 6 rounds a full multicut. Corollary 8 uses the supplied, scaled lengths via Theorem 33. The one-way decomposition discussion at L235 refers to Corollary 8. All retain their original bounds.

## Decompositions and computation

At L196–223 rescale by Δ > 0 so W = Σw/Δ. For 33, any bound for every nonnegative objective at those weights gives a finite distribution with the corresponding marginal bounds via iff_loss. No weight inflation is required for this existence result. The unscaled update at L2290ff relies on logarithmic growth comparable to 1/x even as x tends to zero. Repair/Path.lean and Repair/Update.lean give an obstruction even with minimum choices. The separate scaled procedure trims small weights and doubles retained ones, with total ≤ 2W, and uses n+1 calls to an oracle meeting its actual adjusted budget. The executable chooseCut is exhaustive. Footnote 9 assumes an efficient cut subroutine. No claim here that the printed update works, that the adjusted oracle automatically follows from one fixed-W oracle, or that exhaustive search runs in polynomial time.

For 1, 2, 6 and 9 see [RUNTIME.md](RUNTIME.md) and [EXECUTION.md](EXECUTION.md). The main order and weight factors are unchanged. Polynomial work refers to the explicit tabulated arithmetic model with C fixed or charged by value. Exact rational linear optimization for 6 uses a supplemental external theorem, Schrijver, Theorem 13.4. The LP service is distinct from both the paper's duality citation and the executable exhaustive reference optimizer. No physical bit-time certification is asserted. Other historical comparisons, conjectures, literature bounds and explanatory sketches are outside this internal proof ledger.
