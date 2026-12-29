# Statement inventory

All 34 unique numbered entries in the [v1 source](https://arxiv.org/html/2510.10227v1). A linked declaration can be a counterexample, an alternative or a conditional result, as indicated in the assessment. The accompanying [machine-readable index](inventory.json) maps declarations to their modules.

### [Definition 1.1](https://arxiv.org/pdf/2510.10227v1#page=3) · Implemented

Unit-hop distances above real s exclude exactly walks up to floor(s). No explicit integrality in the statement.

[`IsRealParallelGreedy`](../../LengthExpander/RealParameterArboricity.lean) · [`real_parallelGreedy_iff_floor`](../../LengthExpander/RealParameterArboricity.lean)

### [Theorem 1.2](https://arxiv.org/pdf/2510.10227v1#page=3) · Verified with approved Definition 2.13

Unit capacities and original degrees. Cost ≤ 36t n^(4/t) φm with nonzero output for every m > 0. This implies the retained 256s n^(8/s) and integer 64s n^(4/s) losses. At m = 0 cost is zero.

[`approved_degree_decomposition`](../../LengthExpander/ApprovedDecomposition.lean) · [`exists_real_degree_decomposition`](../../LengthExpander/RealDegreeTheorems.lean) · [`exists_degree_decomposition`](../../LengthExpander/DegreeDecomposition.lean)

### [Theorem 1.3](https://arxiv.org/pdf/2510.10227v1#page=4) · Approved corrected theorem

Real s ≥ 2 gives ceil(8r n^(1/r)) forests for r = floor((s+1)/2). The original unrestricted real exponent is refuted. Even and stronger odd integer bounds retained.

[`parallelGreedy_forest_partition`](../../LengthExpander/ForestPartition.lean) · [`completeBipartite_real_parallelGreedy`](../../LengthExpander/BipartiteCounterexample.lean) · [`no_uniform_four_fifths_forest_bound`](../../LengthExpander/BipartiteCounterexample.lean) · [`real_radius_partition`](../../LengthExpander/RadiusPartition.lean)

### [Theorem 1.4](https://arxiv.org/pdf/2510.10227v1#page=4) · Verified with conventions

Nonempty sparse sequence, original degrees and unit capacities. Actual nonzero scaled union, including s′ below 2. Loss 2048s n^(8/s) for real s and 2048s n^(4/s) for integral s.

[`real_degree_sparseSequence_union`](../../LengthExpander/RealDegreeTheorems.lean) · [`degree_sparseSequence_union`](../../LengthExpander/DegreeUnion.lean) · [`union_nonzero_on_edges`](../../LengthExpander/NonzeroOutput.lean)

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

### [Definition 2.5](https://arxiv.org/pdf/2510.10227v1#page=7) · Exact nonzero condition

Costs sum over actual edges. Positive input volume forces a strictly positive edge increase for s ≥ 1. See 2.13 for the exceptional decomposition inputs.

[`cutCost`](../../LengthExpander/Cuts.lean) · [`actual_cuts`](../../LengthExpander/SharpCutCounterexamples.lean) · [`NonzeroOnEdges`](../../LengthExpander/NonzeroOutput.lean) · [`volume_nonzero_on_edges`](../../LengthExpander/NonzeroOutput.lean) · [`nonzero_necessary`](../../LengthExpander/NonzeroOutput.lean)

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

### [Definition 2.13](https://arxiv.org/pdf/2510.10227v1#page=8) · Approved corrected definition

The cut vanishes on E iff E is empty or N = 0 and every capacity is positive. Expansion at ℓ + hsC and cost ≤ κφN are unchanged. The broader internal IsDecomposition predicate is used only as a proof ingredient here.

[`ZeroException`](../../LengthExpander/ApprovedDecomposition.lean) · [`ApprovedDecomposition`](../../LengthExpander/ApprovedDecomposition.lean) · [`zeroException_iff`](../../LengthExpander/ApprovedDecomposition.lean) · [`approved_zero_iff`](../../LengthExpander/ApprovedDecomposition.lean) · [`rounded_nonzero_iff`](../../LengthExpander/NonzeroOutput.lean)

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

For n > 0 and nr ≤ m there are more than nr/2 paths. At n = 0 the printed lower bound is trivial. The deletion inequality also covers the odd-width boundary range.

[`medium_counting`](../../LengthExpander/DeletionCount.lean) · [`deletion_counting`](../../LengthExpander/DeletionCount.lean)

### [Lemma 3.6](https://arxiv.org/pdf/2510.10227v1#page=10) · Verified for printed even regime

Exact finite sampling at nr ≤ m. The separate low-density case completes the partition. See paper argument for odd intermediate thresholds.

[`full_counting_polynomial`](../../LengthExpander/FixedSizeSampling.lean) · [`uniform_edge_bound`](../../LengthExpander/DensityBound.lean)

### [Theorem 4.1](https://arxiv.org/pdf/2510.10227v1#page=12) · Approved corrected theorem

Finite cuts with M > 0. Nonzero union with sparsity ≤ 512t N^(2/t) T/M at original output parameters, including s′ below 2. Integer strength retained.

[`rounded_union`](../../LengthExpander/RoundedCutBounds.lean) · [`union_sparseCut_explicit`](../../LengthExpander/UnionBoundConstants.lean) · [`sharp_cut_counterexamples`](../../LengthExpander/SharpCutCounterexamples.lean) · [`union_nonzero_on_edges`](../../LengthExpander/NonzeroOutput.lean)

### [Lemma 4.2](https://arxiv.org/pdf/2510.10227v1#page=12) · Verified with printed constant

Finite cuts with M > 0. A general nonnegative arboricity bound α on N-node real s-parallel-greedy graphs suffices for the printed loss 8α. No 2N hypothesis needed.

[`lemma_4_2`](../../LengthExpander/GenericUnion.lean) · [`layered_volume`](../../LengthExpander/AppendixBridge.lean) · [`cap_order`](../../LengthExpander/GenericUnion.lean) · [`roles_card`](../../LengthExpander/RoleSelection.lean) · [`support_injection`](../../LengthExpander/SupportDispersion.lean) · [`generic_volume`](../../LengthExpander/GenericUnion.lean) · [`union_nonzero_on_edges`](../../LengthExpander/NonzeroOutput.lean)

### [Theorem 5.1](https://arxiv.org/pdf/2510.10227v1#page=12) · Verified with both approved corrections

Every fixed b > 8 gives slack b t (2N)^(2/t) at the original scale hs with the exact zero exception. Radius rounding preserves integer strengths. The auxiliary bound with b = 8 alone allows a zero cut more broadly.

[`approved_decomposition`](../../LengthExpander/ApprovedDecomposition.lean) · [`rounded_decomposition`](../../LengthExpander/RoundedCutBounds.lean) · [`rounded_nonzero_iff`](../../LengthExpander/NonzeroOutput.lean) · [`exists_direct_decomposition`](../../LengthExpander/DirectDecomposition.lean) · [`sharp_cut_counterexamples`](../../LengthExpander/SharpCutCounterexamples.lean)

### [Lemma 5.2](https://arxiv.org/pdf/2510.10227v1#page=13) · Verified

Cost ≤ φN. Both equalities using φ in the proof need inequalities.

[`sparseCut_size_bound`](../../LengthExpander/Cuts.lean)

### [Definition A.1](https://arxiv.org/pdf/2510.10227v1#page=14) · Approved ordered representation

Use separate outgoing and incoming representatives. For every ordered pair (u,v) the number of stage edges from the outgoing fiber of u to the incoming fiber of v is exactly Dᵢ(u,v). The printed single-pool rule fails for a one-way unit.

[`demandAllocation`](../../LengthExpander/DirectedDemandMatching.lean) · [`DemandAllocation`](../../LengthExpander/DirectedDemandMatching.lean) · [`graph_matching`](../../LengthExpander/DirectedDemandMatching.lean) · [`approved_A1`](../../LengthExpander/ApprovedMatching.lean) · [`graph_edge_projection`](../../LengthExpander/DirectedDemandMatching.lean) · [`card_directedCopies`](../../LengthExpander/DirectedDemandMatching.lean) · [`familyGraph`](../../LengthExpander/DemandMatchingFamily.lean) · [`asymmetric_demand_not_undirected_count`](../../LengthExpander/SourceCorrections.lean)

### [Lemma A.2](https://arxiv.org/pdf/2510.10227v1#page=15) · Verified at both approved graph orders

At the actual prefixes the full 2N-vertex union and every induced graph selecting one role per copy on N vertices are real s-parallel greedy in reverse stage order. The conditional result for supplied single-pool matchings also holds.

[`approved_A2`](../../LengthExpander/ApprovedMatching.lean) · [`parallelGreedy`](../../LengthExpander/SequentialDemandGeometry.lean) · [`parallelGreedy_comap`](../../LengthExpander/HereditaryDensity.lean) · [`role_inj`](../../LengthExpander/RoleSelection.lean) · [`cap_order`](../../LengthExpander/GenericUnion.lean) · [`union_A2`](../../LengthExpander/AppendixBridge.lean) · [`literal_trace`](../../LengthExpander/AppendixProposal.lean)

### [Definition A.3](https://arxiv.org/pdf/2510.10227v1#page=15) · Existence and arbitrary matchings

Given child sets excluding their own parent, perfect pairings exist after odd sets acquire that parent. Orient each matched pair once.

[`existence_A3`](../../LengthExpander/AppendixBridge.lean) · [`TreeMatchings`](../../LengthExpander/SourceDetails.lean) · [`treeDemand`](../../LengthExpander/SourceDetails.lean)

### [Lemma A.4](https://arxiv.org/pdf/2510.10227v1#page=16) · Verified in general child-set form

Every covering family of child sets for nonroot vertices and every supplied matching give mass at least (n−1)/2. Rooting data are inputs.

[`lemma_A4`](../../LengthExpander/SourceDetails.lean) · [`tree_size`](../../LengthExpander/SourceDetails.lean)

### [Definition A.5](https://arxiv.org/pdf/2510.10227v1#page=16) · Approved replacement

Sum integral A-respecting maxima on projected pairs of distinct copies at distance one or two in each nonempty multiplicity layer. The empty sum is zero. Repetitions may make the aggregate exceed A outside the cut setting.

[`best`](../../LengthExpander/AppendixProposal.lean) · [`best_spec`](../../LengthExpander/AppendixProposal.lean) · [`layer`](../../LengthExpander/AppendixProposal.lean) · [`disperse`](../../LengthExpander/AppendixProposal.lean) · [`count_layers`](../../LengthExpander/AppendixProposal.lean) · [`half_not_integral`](../../LengthExpander/SourceCorrections.lean)

### [Lemma A.6](https://arxiv.org/pdf/2510.10227v1#page=16) · Verified with approved construction

For any forest bound K on the simple union, Σᵢ |Dᵢ| ≤ 4K|Δ|. Handles repetitions, reciprocal units and zero. The universal ordered version uses its own two-role graph and forest bound.

[`repaired_A6`](../../LengthExpander/AppendixProposal.lean) · [`literal_A6`](../../LengthExpander/AppendixProposal.lean) · [`directed_A6`](../../LengthExpander/AppendixProposal.lean) · [`best_mass`](../../LengthExpander/AppendixProposal.lean)

### [Lemma A.7](https://arxiv.org/pdf/2510.10227v1#page=16) · Approved stagewise and attaining versions

Respecting witnesses near at the actual prefix and strictly separated give the actual-mass bound and strict union geometry. Attainment gives the original maximum-volume bound. For the same output the N-vertex cap suffices in 4.2.

[`once`](../../LengthExpander/AppendixProposal.lean) · [`no_repetitions`](../../LengthExpander/AppendixProposal.lean) · [`dispersion_geometry`](../../LengthExpander/AppendixProposal.lean) · [`repaired_A7`](../../LengthExpander/AppendixProposal.lean) · [`attaining_A7`](../../LengthExpander/AppendixProposal.lean) · [`literal_A7`](../../LengthExpander/AppendixProposal.lean) · [`directed_A7`](../../LengthExpander/AppendixProposal.lean) · [`role_transfer`](../../LengthExpander/AppendixProposal.lean) · [`all_cuts`](../../LengthExpander/AppendixProposal.lean)
