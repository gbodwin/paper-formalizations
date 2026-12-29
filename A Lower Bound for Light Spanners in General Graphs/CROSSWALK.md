# Claim crosswalk for arXiv:2406.04459v3

Page numbers count the PDF title page. The links point into the checked source, including the two graph libraries already in this repository. The authors’ manuscript is the only paper version used. The abstract and Table 1 restate the principal lower bound. Historical results, the conjectures and the two hypothetical improvements in Theorem 9 have the status indicated below. Historical attribution and observations about what was open are outside the mathematical checks.

## Conventions and corrections

1. In §1 and §3 the family formulation uses each sufficiently large order, with constants chosen first. The extremal function is the maximum edge count with girth strictly greater than 2k. The all-pairs statements use a connected input with positive weights for MST lightness. Sparsity and the rigidity argument need no connectedness. Acyclic graphs meet every finite strict girth threshold.
2. The approved citation correction restricts Theorems 3 and 15 to 0 < ε < 1. The external result used as a hypothesis is Theorem 15. Theorem 9 keeps both improvements exactly as proposed. The calculation in the tentative construction of §1.2 only bounds the weight ratio given a heavy edge count and MST bound. It makes no claim about an embedding that preserves girth.
3. In §2.1 only 2c of the opposite positions have the specified edge in the 2c-edge path. Fixing the start and direction removes that multiplicity. In the last construction bullet in §2.2 the object tested for low-weight cycles is the expanded graph H′. The threshold is inclusive for deletion and strict for survival.
4. In Lemma 11 substitute n = εN/(4k). Keep the factor 1/k in the final estimate. In Lemma 12 a pure spanning cycle is handled separately. A projection is first a closed trail. Its shortness forces simplicity. In Lemma 13 the joining budget is an upper bound, with unused steps allowed. A negative budget gives the empty event. Lemma 14 counts actual short cycles and uses a sum over outcomes, without independence between different cycles.
5. In §2.4 write p = (k−1)(2k+2c) and a = k+2c. The exponent denominator p+a equals 2k²+2kc−k. The exact condition uses (64D)^p N^a ≤ 4^a (ks)^(p+a), where d^(k−1) ≤ D^(k−1)n. The proof only invokes a sufficient bound. It does not require equality for the implicit setting c = ⌊kε⌋. For fixed k the construction takes c = 0 for every sufficiently large output order. For an arbitrary order, extra vertices extend the last spacer.

## Statements and proof dependencies

### PDF p. 2 · Definitions 1–2 · Checked

A spanner is a subgraph satisfying all pairwise distance inequalities. Lightness uses the total weight of any minimum spanning tree of the original graph.

[`isSpanner_iff_distance`](../An%20Alternate%20Proof%20of%20Near-Optimal%20Light%20Spanners/LightSpanners/Distance.lean#L88) · [`Input`](BodwinFlics/Statements.lean#L22) · [`ratio`](BodwinFlics/Statements.lean#L33) · [`ratio_eq`](BodwinFlics/Statements.lean#L41)

### PDF p. 2 · Theorem 1 · Checked

For positive weights and k ≥ 1, the greedy spanner of stretch 2k−1 has at most 2n^(1+1/k) edges. Lean uses the finite Moore bound. The matching lower bounds on sparsity and lightness follow on the same connected unit witness under GC(k).

[`theorem1`](BodwinFlics/Statements.lean#L86) · [`moore_edge_bound`](../A%20Trivial%20Yet%20Optimal%20Solution%20to%20Vertex%20Fault%20Tolerant%20Spanners/VFTSpanners/Moore.lean#L202) · [`connected_extremizer`](BodwinFlics/Fidelity.lean#L261) · [`unweighted_family`](BodwinFlics/Fidelity.lean#L299)

### PDF p. 2 · Conjecture 2 · Assumption

GC(k) says γ(n,2k) is at least a fixed positive multiple of n^(1+1/k) for all sufficiently large n. GC(1) follows from complete graphs. The verification assumes no general solution.

[`gamma`](BodwinFlics/Statements.lean#L11) · [`GC`](BodwinFlics/Statements.lean#L17) · [`gc_one`](BodwinFlics/Statements.lean#L102)

### PDF p. 2 · Theorem 3 · Cited

For 0 < ε < 1 the lightness bound is O(n^(1/k)/ε). Lean derives it from the cited Theorem 15 and the Moore bound, with constant 2B.

[`Cited3`](BodwinFlics/Technical.lean#L22) · [`theorem3_of_theorem15`](BodwinFlics/Technical.lean#L30) · [`unbounded_epsilon`](BodwinFlics/Comparison.lean#L12)

### PDF p. 3 · Theorem 4 · Conditional

Assuming GC(k−1), the construction works at every sufficiently large output order N. Constants depend on fixed k and the conjecture witness. A separate Lean signature uses the distance inequalities and quantifies over every MST. The impossibility of an ε-independent constant follows already at k = 2. The separate slowly growing parameter observation allows constants depending on k and assumes the family of girth conjectures.

[`Scale`](BodwinFlics/Statements.lean#L51) · [`GirthFamily`](BodwinFlics/Statements.lean#L62) · [`LowerFamily`](BodwinFlics/Statements.lean#L56) · [`girth_construction`](BodwinFlics/Main.lean#L15) · [`theorem4`](BodwinFlics/Main.lean#L55) · [`theorem4_distance`](BodwinFlics/StatementCheck.lean#L9) · [`epsilon_necessary`](BodwinFlics/Fidelity.lean#L321) · [`slowly_growing`](BodwinFlics/Fidelity.lean#L214)

### PDF p. 3 · Corollary 5 · Conditional

Every order n ≥ 2 has a witness for the Ω_k(n^(2/(2k−1))) lower bound at exact stretch 2k−1, assuming GC(k−1). The stretch-three case is unconditional. The family also supplies the singleton, whose ratio is 0 under totalized division.

[`FixedStretch`](BodwinFlics/Statements.lean#L69) · [`corollary5`](BodwinFlics/Main.lean#L59) · [`corollary5_all_nontrivial_orders`](BodwinFlics/FiniteOrders.lean#L33) · [`corollary5_distance`](BodwinFlics/StatementCheck.lean#L36) · [`three_spanners`](BodwinFlics/Main.lean#L63) · [`corollary5_positive_orders`](BodwinFlics/Fidelity.lean#L54) · [`unit_lower_bound`](BodwinFlics/Fidelity.lean#L33)

### PDF p. 4 · Definition 3 · Checked

Normalize each cycle by its maximum edge weight. A strict girth threshold means all cycles exceed it. This convention also handles acyclic inputs.

[`normalizedCycleWeight`](../An%20Alternate%20Proof%20of%20Near-Optimal%20Light%20Spanners/LightSpanners/Girth.lean#L80) · [`weightedGirthAbove_iff_normalized`](../An%20Alternate%20Proof%20of%20Near-Optimal%20Light%20Spanners/LightSpanners/Girth.lean#L84)

### PDF p. 4 · Theorem 6 · Checked

The greedy construction has weighted girth above t+1. Conversely, removing any edge from such a graph rules out stretch t. The reduction uses the gap between (1+ε)2k and (1+ε)(2k−1)+1. The two sets of upper bounds coincide at each fixed stretch and order.

[`theorem6_exists`](BodwinFlics/Rigidity.lean#L23) · [`theorem6_rigid`](BodwinFlics/Rigidity.lean#L33) · [`construction_rigid`](BodwinFlics/Rigidity.lean#L55) · [`girth_spanner_equivalence`](BodwinFlics/Fidelity.lean#L15)

### PDF p. 4 · Conjecture 7 · Open

The original question asks whether an unweighted graph can maximize lightness at an exact integer girth. The two variants below leave that question open at feasible integer values.

[`Exact`](BodwinFlics/Nonintegral.lean#L10) · [`ExactMax`](BodwinFlics/Nonintegral.lean#L14)

### PDF p. 4 · Corollary 8 · strict · Checked

For every sufficiently large order, a graph of weighted girth strictly above 4 beats every unweighted competitor of the same order and strict girth threshold. For even g = 2k ≥ 4 the same argument assumes GC(k−1).

[`StrictMax`](BodwinFlics/Weighted.lean#L14) · [`unweighted_moore`](BodwinFlics/Weighted.lean#L31) · [`strict_gap_even`](BodwinFlics/FiniteOrders.lean#L51) · [`corollary8_strict`](BodwinFlics/Main.lean#L70) · [`corollary8`](BodwinFlics/Main.lean#L75)

### PDF p. 4 · Corollary 8 · real · Checked

An eight-cycle with seven unit edges and one edge of weight 2 has weighted girth 9/2. An unweighted graph with a cycle has integer girth, so no such graph qualifies for this exact value.

[`exact_nine_halves`](BodwinFlics/Nonintegral.lean#L53) · [`exact_unit_integral`](BodwinFlics/Nonintegral.lean#L18) · [`corollary8_nonintegral`](BodwinFlics/Nonintegral.lean#L93)

### PDF p. 5 · Theorem 9 · Conditional

Given the cited Theorem 15, either proposed improvement would imply the girth conjecture at every fixed k. Both improvements still assume GC(k−1). The proof fixes ε = 1/2 in the first case and derives ε < 1 from the original scale in the second. The separate tentative embedding estimate later on PDF page 5 uses only the weight and density inequalities.

[`AllEpsilon`](BodwinFlics/Technical.lean#L50) · [`FullInverse`](BodwinFlics/Technical.lean#L58) · [`Improvement`](BodwinFlics/Technical.lean#L101) · [`scale_eventually_lt_one`](BodwinFlics/Technical.lean#L66) · [`comparison_constant`](BodwinFlics/Comparison.lean#L39) · [`comparison_inverse`](BodwinFlics/Comparison.lean#L24) · [`step_all_epsilon`](BodwinFlics/Technical.lean#L78) · [`step_full_inverse`](BodwinFlics/Technical.lean#L91) · [`girth_induction`](BodwinFlics/Comparison.lean#L48) · [`theorem9_step`](BodwinFlics/Technical.lean#L105) · [`theorem9_with_base`](BodwinFlics/Technical.lean#L113) · [`theorem9`](BodwinFlics/Technical.lean#L120) · [`embedding_weight`](BodwinFlics/Fidelity.lean#L342)

### PDF p. 6 · Lemma 10 · Conditional

From GC(r), choose bipartite graphs on m vertices with degrees between t² and Ct² and m comparable to (Ct²)^(r). For each specified edge and c ≥ 1 the count at length 2r+2c is at most m(Ct²)^(2c−1). A further balanced split makes the bound uniform in c, with count raised to r at most m^(r+2c−1).

[`dense_cut`](BodwinFlics/Bipartition.lean#L70) · [`retained_core`](BodwinFlics/Core.lean#L9) · [`split_degree`](BodwinFlics/Split.lean#L110) · [`split_girth`](BodwinFlics/Split.lean#L48) · [`lemma10_edge_count`](BodwinFlics/CycleCount.lean#L85) · [`lemma10_family`](BodwinFlics/SourceFamily.lean#L48) · [`lemma10_uniform`](BodwinFlics/Fidelity.lean#L72)

### PDF p. 8 · Construction · Checked

Place the source edges at independently chosen offsets inside their endpoint clusters. Chords avoid the unit cycle and remain distinct. Remove every chord lying on a cycle of normalized weight at most 2k(1+ε).

[`slot`](BodwinFlics/Clusters.lean#L10) · [`port`](BodwinFlics/Embedding.lean#L10) · [`liftEdge_inj`](BodwinFlics/Embedding.lean#L21) · [`chords_card`](BodwinFlics/Embedding.lean#L33) · [`valid_chords`](BodwinFlics/Embedding.lean#L54) · [`Threatened`](BodwinFlics/Pruning.lean#L10) · [`pruned_girth`](BodwinFlics/Pruning.lean#L43)

### PDF p. 8 · Lemma 11 · Checked

The unit cycle gives an MST of weight N−1. If at least a fraction 1/P of m heavy edges survive, the ratio is at least ms/[P(N−1)], where s = 1/ε. The power calculation gives the paper’s dependence on N, k and ε. With source density constant 1/B, the finite result gives N ≤ (32BPk)^(k−1) s ℓ^(k−1).

[`unit_spanning`](BodwinFlics/Spanning.lean#L73) · [`lemma11`](BodwinFlics/Spanning.lean#L102) · [`after_deletion`](BodwinFlics/Pruning.lean#L71) · [`lemma11_scale`](BodwinFlics/GeneralConstruction.lean#L51) · [`lemma11_uniform`](BodwinFlics/Fidelity.lean#L151)

### PDF p. 9 · Lemma 12 · Checked

A short lifted cycle has at least 2k and at most 2k(1+ε) chords. The projection is a nonempty closed trail, with no repeated edge. Below twice the girth the trail is a simple cycle.

[`short_arc`](BodwinFlics/Clusters.lean#L65) · [`project_walk`](BodwinFlics/Projection.lean#L32) · [`project_cycle`](BodwinFlics/CycleProjection.lean#L12) · [`lemma12`](BodwinFlics/CycleProjection.lean#L55) · [`circuit_short`](BodwinFlics/Circuit.lean#L13)

### PDF p. 9 · Lemma 13 · Checked

For any source cycle of length L = 2k+2c, the probability that its lift meets the threshold is at most (8ε)^(L)/L!. Direct shortest arcs realize the event, and each local incidence uses a distinct random coordinate.

[`direct_shortest`](BodwinFlics/Arcs.lean#L65) · [`lift_path`](BodwinFlics/LiftPath.lean#L31) · [`realized_eq`](BodwinFlics/Realization.lean#L19) · [`cycle_incidence`](BodwinFlics/Incidences.lean#L112) · [`bars_injective`](BodwinFlics/EndpointCount.lean#L58) · [`restriction_count`](BodwinFlics/IncidenceSampling.lean#L44) · [`lemma13_realized`](BodwinFlics/Realization.lean#L62)

### PDF p. 10 · Lemma 14 · Checked

The expected number of actual short lifted cycles through one chord is at most 4^(−(c+1)) under the stated small-ε condition. The proof shows that two different short cycles cannot project to the same ordered source cycle. The checked sufficient constant is 1/(64D) under the degree bound d^(k−1) ≤ D^(k−1)n.

[`chords_determine`](BodwinFlics/ChordUniqueness.lean#L69) · [`mem_lifted`](BodwinFlics/LiftedCycles.lean#L60) · [`actual_count`](BodwinFlics/Expected.lean#L13) · [`lemma14`](BodwinFlics/Expected.lean#L47) · [`factorial_root`](BodwinFlics/Cutoff.lean#L8) · [`cutoff_of_regime`](BodwinFlics/Cutoff.lean#L66) · [`lemma14_from_regime`](BodwinFlics/Fidelity.lean#L134)

### PDF p. 11 · Section 2.4 · Checked

The finite inequalities hold for arbitrary k ≥ 2 and integral s ≥ 3 satisfying the cutoffs through ⌊k/s⌋. For fixed k the explicit choice has s > 2k, so only c = 0 remains. One outcome keeps at least half the chords. The general output-order inequality implies the lightness estimate simultaneously for every eligible spanner.

[`Regime`](BodwinFlics/Cutoff.lean#L19) · [`regime_of_max`](BodwinFlics/Cutoff.lean#L22) · [`regime_output`](BodwinFlics/Cutoff.lean#L92) · [`expected_all`](BodwinFlics/GeneralCycles.lean#L60) · [`general_construction`](BodwinFlics/GeneralConstruction.lean#L35) · [`finite_construction`](BodwinFlics/Construction.lean#L60) · [`integral_bracket`](BodwinFlics/Sizes.lean#L9) · [`capacity_param`](BodwinFlics/Parameters.lean#L26) · [`cutoff_param`](BodwinFlics/Parameters.lean#L33) · [`integral_scale`](BodwinFlics/Sizes.lean#L35) · [`light_from_parameters`](BodwinFlics/Sizes.lean#L59) · [`cutoff_exponent`](BodwinFlics/Fidelity.lean#L203) · [`variable_parameters`](BodwinFlics/Fidelity.lean#L170)

### PDF p. 12 · Theorem 15 · Cited

For 0 < ε < 1, some eligible spanner satisfies n ε ℓ ≤ B γ(n,2k). Theorem 9 takes this external bound as an explicit premise. Its constant B is uniform in k, n and ε.

[`gamma`](BodwinFlics/Statements.lean#L11) · [`ExtremalUpper`](BodwinFlics/Technical.lean#L13) · [`Cited15`](BodwinFlics/Technical.lean#L18) · [`unbounded_epsilon`](BodwinFlics/Comparison.lean#L12)
