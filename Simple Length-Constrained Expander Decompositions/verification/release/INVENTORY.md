# Statement inventory

All 34 unique numbered entries in the [v1 source](https://arxiv.org/html/2510.10227v1). A linked declaration can be a counterexample, an alternative or a conditional result, as indicated in the assessment. The accompanying [machine-readable index](inventory.json) maps declarations to their modules.

### [Definition 1.1](https://arxiv.org/pdf/2510.10227v1#page=3) · Implemented

Unit-hop distances above real s exclude exactly walks up to floor(s). No explicit integrality in the statement.

[`IsRealParallelGreedy`](../../LengthExpander/RealParameterArboricity.lean) · [`real_parallelGreedy_iff_floor`](../../LengthExpander/RealParameterArboricity.lean)

### [Theorem 1.2](https://arxiv.org/pdf/2510.10227v1#page=3) · Verified with conventions

Unit capacities and original degrees. Cost ≤ 256s n^(8/s) φm for real s, ≤ 64s n^(4/s) φm for integral s. Zero decomposition allowed.

[`exists_real_degree_decomposition`](../../LengthExpander/RealDegreeTheorems.lean) · [`exists_degree_decomposition`](../../LengthExpander/DegreeDecomposition.lean)

### [Theorem 1.3](https://arxiv.org/pdf/2510.10227v1#page=4) · Author decision pending

Unrestricted real exponent refuted. Integer result verified. Separate real alternative gives ceil(8r n^(1/r)) forests for r = floor((s+1)/2). No replacement authorized here.

[`parallelGreedy_forest_partition`](../../LengthExpander/ForestPartition.lean) · [`completeBipartite_real_parallelGreedy`](../../LengthExpander/BipartiteCounterexample.lean) · [`no_uniform_four_fifths_forest_bound`](../../LengthExpander/BipartiteCounterexample.lean) · [`real_radius_partition`](../../LengthExpander/RadiusPartition.lean)

### [Theorem 1.4](https://arxiv.org/pdf/2510.10227v1#page=4) · Verified with conventions

Nonempty sparse sequence, original degrees and unit capacities. Exact scaled union. Loss 2048s n^(8/s) for real s and 2048s n^(4/s) for integral s.

[`real_degree_sparseSequence_union`](../../LengthExpander/RealDegreeTheorems.lean) · [`degree_sparseSequence_union`](../../LengthExpander/DegreeUnion.lean)

### [Theorem 2.1](https://arxiv.org/pdf/2510.10227v1#page=6) · Cited and bypassed

The Nash–Williams density test uses nonempty subsets and integer forest counts. No invocation in Lean. The empty subset violates the printed test for positive α.

[`partition_of_forest_cover`](../../LengthExpander/ForestPartition.lean)

### [Definition 2.2](https://arxiv.org/pdf/2510.10227v1#page=6) · Implemented

Natural ordered demand and size. Positive entries have actual witnessing walks of bounded length.

[`demandSize`](../../LengthExpander/Demands.lean) · [`CutWitness`](../../LengthExpander/Cuts.lean)

### [Definition 2.3](https://arxiv.org/pdf/2510.10227v1#page=6) · Implemented in broader scope

General statements allow arbitrary integral budgets. The original capacity-weighted degree upper bound is therefore included.

[`weightSize`](../../LengthExpander/Demands.lean)

### [Definition 2.4](https://arxiv.org/pdf/2510.10227v1#page=6) · Implemented

All row and column sums separately bounded. Equivalent to the printed maximum.

[`Respects`](../../LengthExpander/Demands.lean)

### [Definition 2.5](https://arxiv.org/pdf/2510.10227v1#page=7) · Convention

Nonnegative increases. Cost sums over actual edges. Decompositions may be zero. Positive-volume sparse inputs in the counterexample are nonzero on actual edges.

[`cutCost`](../../LengthExpander/Cuts.lean) · [`actual_cuts`](../../LengthExpander/SharpCutCounterexamples.lean)

### [Definition 2.6](https://arxiv.org/pdf/2510.10227v1#page=7) · Implemented

Scale b applies ℓ + bC. All theorem scales are real.

[`applyCut`](../../LengthExpander/Metric.lean)

### [Definition 2.7](https://arxiv.org/pdf/2510.10227v1#page=7) · Implemented

Every walk has length strictly above threshold. On finite nonnegative graphs a minimum exists among simple paths for connected pairs.

[`Far`](../../LengthExpander/Metric.lean) · [`far_iff_not_near`](../../LengthExpander/Metric.lean)

### [Definition 2.8](https://arxiv.org/pdf/2510.10227v1#page=7) · Implemented

Exact partial sum and equality with total mass iff every positive entry is separated.

[`separatedVolume`](../../LengthExpander/SourceDetails.lean) · [`full_separation_iff`](../../LengthExpander/SourceDetails.lean)

### [Definition 2.9](https://arxiv.org/pdf/2510.10227v1#page=7) · Implemented

Bounded natural maximum and an attained respecting integral witness.

[`demandVolume`](../../LengthExpander/Cuts.lean) · [`exists_volume_witness`](../../LengthExpander/Cuts.lean)

### [Definition 2.10](https://arxiv.org/pdf/2510.10227v1#page=7) · Positive denominator

The quotient inequality is cross-multiplied only at positive volume. No claim at an undefined ratio.

[`SparseCut`](../../LengthExpander/Cuts.lean)

### [Definition 2.11](https://arxiv.org/pdf/2510.10227v1#page=8) · Verified for finite lists

Lengths include all earlier cuts at scale hs. Every sparse step strictly decreases near ordered pairs. Thus even an arbitrarily continued sparse sequence terminates.

[`SparseSequence`](../../LengthExpander/FiniteTermination.lean) · [`exists_finite_maximal_sequence`](../../LengthExpander/FiniteTermination.lean)

### [Definition 2.12](https://arxiv.org/pdf/2510.10227v1#page=8) · Implemented

Absence of sparse cuts under the positive-volume convention.

[`IsExpander`](../../LengthExpander/Cuts.lean)

### [Definition 2.13](https://arxiv.org/pdf/2510.10227v1#page=8) · Zero-output convention

Cost ≤ κφN and expansion after adding hsC. Definition 2.5 literally forbids zero even on edgeless inputs.

[`IsDecomposition`](../../LengthExpander/Cuts.lean)

### [Definition 3.1](https://arxiv.org/pdf/2510.10227v1#page=9) · Implemented

Increasing matching indices. Required short walks are simple.

[`Increasing`](../../LengthExpander/ParallelGreedy.lean) · [`increasing_isPath`](../../LengthExpander/IncreasingPaths.lean)

### [Lemma 3.2](https://arxiv.org/pdf/2510.10227v1#page=9) · Verified

A unique largest index on a cycle of length at most s+1 would contradict earlier-walk exclusion.

[`short_cycle_max_twice`](../../LengthExpander/ParallelGreedy.lean)

### [Lemma 3.3](https://arxiv.org/pdf/2510.10227v1#page=9) · Verified

At most one increasing walk per ordered endpoint pair at fixed radius with 2r ≤ s+1.

[`increasing_walk_unique`](../../LengthExpander/ParallelGreedy.lean) · [`monotoneCount_le_square`](../../LengthExpander/DispersionCount.lean)

### [Lemma 3.4](https://arxiv.org/pdf/2510.10227v1#page=10) · Verified for positive vertex count

Total travel 2m yields a length-r prefix if nr ≤ 2m. The entire trajectory need not be simple.

[`graph_hiker_total_travel`](../../LengthExpander/HikerCount.lean) · [`weak_counting_path`](../../LengthExpander/IncreasingPaths.lean)

### [Lemma 3.5](https://arxiv.org/pdf/2510.10227v1#page=10) · Verified

At nr ≤ m there are more than nr/2 paths. The deletion inequality also covers the odd-width boundary range.

[`medium_counting`](../../LengthExpander/DeletionCount.lean) · [`deletion_counting`](../../LengthExpander/DeletionCount.lean)

### [Lemma 3.6](https://arxiv.org/pdf/2510.10227v1#page=10) · Verified for printed even regime

Exact finite sampling at nr ≤ m. The separate low-density case completes the partition. See paper argument for odd intermediate thresholds.

[`full_counting_polynomial`](../../LengthExpander/FixedSizeSampling.lean) · [`uniform_edge_bound`](../../LengthExpander/DensityBound.lean)

### [Theorem 4.1](https://arxiv.org/pdf/2510.10227v1#page=12) · Approved corrected theorem

Finite cuts with M > 0. Output sparsity ≤ 512t N^(2/t) T/M at original real output parameters. Integer bound retained.

[`rounded_union`](../../LengthExpander/RoundedCutBounds.lean) · [`union_sparseCut_explicit`](../../LengthExpander/UnionBoundConstants.lean) · [`sharp_cut_counterexamples`](../../LengthExpander/SharpCutCounterexamples.lean)

### [Lemma 4.2](https://arxiv.org/pdf/2510.10227v1#page=12) · Verified with printed constant

For a general nonnegative arboricity bound α on N-node real s-parallel-greedy graphs the loss is exactly bounded by 8α. No 2N hypothesis needed.

[`lemma_4_2`](../../LengthExpander/GenericUnion.lean) · [`cap_order`](../../LengthExpander/GenericUnion.lean) · [`roles_card`](../../LengthExpander/RoleSelection.lean) · [`support_injection`](../../LengthExpander/SupportDispersion.lean) · [`generic_volume`](../../LengthExpander/GenericUnion.lean)

### [Theorem 5.1](https://arxiv.org/pdf/2510.10227v1#page=12) · Approved corrected theorem

Slack 8t (2N)^(2/t) at the actual hs scale, under zero-output convention. Integer bound retained.

[`rounded_decomposition`](../../LengthExpander/RoundedCutBounds.lean) · [`exists_direct_decomposition`](../../LengthExpander/DirectDecomposition.lean) · [`sharp_cut_counterexamples`](../../LengthExpander/SharpCutCounterexamples.lean)

### [Lemma 5.2](https://arxiv.org/pdf/2510.10227v1#page=13) · Verified

Cost ≤ φN. Both equalities using φ in the proof need inequalities.

[`sparseCut_size_bound`](../../LengthExpander/Cuts.lean)

### [Definition A.1](https://arxiv.org/pdf/2510.10227v1#page=14) · Literal encoding fails

Undirected counts are symmetric. One distinct edge per directed unit can exceed available copies. The proof uses separate directed copies and then selects roles.

[`asymmetric_demand_not_undirected_count`](../../LengthExpander/SourceCorrections.lean) · [`twoWay_exceeds_copy_capacity`](../../LengthExpander/SourceCorrections.lean)

### [Lemma A.2](https://arxiv.org/pdf/2510.10227v1#page=15) · Conditional and replaced

The claimed single-pool matching need not exist. Reverse ordering works when it exists. Role selection gives genuine N-node subgraphs with the required property.

[`parallelGreedy`](../../LengthExpander/SequentialDemandGeometry.lean) · [`parallelGreedy_comap`](../../LengthExpander/HereditaryDensity.lean) · [`cap_order`](../../LengthExpander/GenericUnion.lean)

### [Definition A.3](https://arxiv.org/pdf/2510.10227v1#page=15) · Arbitrary supplied matchings

Augment odd child sets by the parent. Endpoint lists are permutations of augmented child sets, with one canonical direction per pair.

[`TreeMatchings`](../../LengthExpander/SourceDetails.lean) · [`treeDemand`](../../LengthExpander/SourceDetails.lean)

### [Lemma A.4](https://arxiv.org/pdf/2510.10227v1#page=16) · Verified in general child-set form

Every covering family of child sets for nonroot vertices and every supplied matching give mass at least (n−1)/2. Rooting data are inputs.

[`lemma_A4`](../../LengthExpander/SourceDetails.lean) · [`tree_size`](../../LengthExpander/SourceDetails.lean)

### [Definition A.5](https://arxiv.org/pdf/2510.10227v1#page=16) · Invalid as integral demand

The factor 1/(2α) can give 1/2. At α = 0 it is undefined. The generic proof constructs an integral demand by Hall's theorem.

[`half_not_integral`](../../LengthExpander/SourceCorrections.lean) · [`support_demand`](../../LengthExpander/SupportDispersion.lean)

### [Lemma A.6](https://arxiv.org/pdf/2510.10227v1#page=16) · False as universally stated

Repeated stages may reuse edges. Only arithmetic conditional on positive α and exact edge accounting is verified for this formula.

[`forest_mass`](../../LengthExpander/SourceDetails.lean)

### [Lemma A.7](https://arxiv.org/pdf/2510.10227v1#page=16) · False as universally stated

An arbitrary separated demand can be much smaller than the maximum. The successful proof uses stagewise near maximizing witnesses and preserves strict separation.

[`short_pair_near`](../../LengthExpander/DispersedPairGeometry.lean) · [`short_pair_far`](../../LengthExpander/RealCutSequence.lean) · [`short_pair_far`](../../LengthExpander/DispersedPairGeometry.lean) · [`generic_volume`](../../LengthExpander/GenericUnion.lean)
