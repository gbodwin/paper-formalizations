import DirectedFlowCutGap.CompactUniformSupport
import DirectedFlowCutGap.ActualGroupedMarginal

/-! A small distinct support gives a short grouped list. The loss is local
to the actual uniform distribution and preserves the original graph weights. -/
namespace DirectedFlowCutGap.CompactGroupedSupport

open scoped NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)

variable {n : Nat}

def family (A : Adjacency n) (w : Weights n) : List (Finset (Fin n × Fin n)) :=
  CompactUniformSupport.compact (TwoSidedGroupedDistanceCover.family A w)

theorem family_spec (A : Adjacency n) (w : Weights n) :
    0 < (family A w).length ∧
      (family A w).length ≤ 2*(TwoSidedGroupedDistanceCover.family A w).dedup.length ∧
      ∀ X ∈ family A w, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X
        (edgeThresholdDemands (graph A) (weights w)) := by
  have original := TwoSidedGroupedDistanceCover.family_spec A w
  exact ⟨CompactUniformSupport.compact_nonempty _ original.1,
    (CompactUniformSupport.compact_horizon _ original.1).2,
    fun X member => original.2.2.1 X (CompactUniformSupport.compact_member member)⟩

theorem family_marginal (A : Adjacency n) (w : Weights n) {b : Nat}
    (allowance : ActualGroupedMarginal.allowance A w ≤ b) :
    ∀ e ∈ graphEdges (graph A),
      ((family A w).countP (fun cut => decide (e ∈ cut)) : ℝ≥0) ≤
        (family A w).length*(2*(b : ℝ≥0))*weights w e := by
  intro e actual
  let original := TwoSidedGroupedDistanceCover.family A w
  let shorter := family A w
  let event := fun (cut : Finset (Fin n × Fin n)) => decide (e ∈ cut)
  have nonempty : 0 < original.length := (TwoSidedGroupedDistanceCover.family_spec A w).1
  have positive : (0 : ℝ≥0) < original.length := by exact_mod_cast nonempty
  have counts : (original.length : ℝ≥0)*(shorter.countP event : ℝ≥0) ≤
      2*(shorter.length : ℝ≥0)*(original.countP event : ℝ≥0) := by
    exact_mod_cast CompactUniformSupport.compact_event original nonempty event
  have originalBound : (original.countP event : ℝ≥0) ≤
      original.length*(b : ℝ≥0)*weights w e :=
    (ActualGroupedMarginal.allowance_iff A w b).mp allowance e actual
  apply (mul_le_mul_iff_of_pos_left positive).mp
  calc
    _ ≤ 2*(shorter.length : ℝ≥0)*((original.length : ℝ≥0)*(b : ℝ≥0)*weights w e) :=
      counts.trans (mul_le_mul_of_nonneg_left originalBound bot_le)
    _ = _ := by ring

theorem family_original_factor (A : Adjacency n) (w : Weights n)
    (fits : 2*ActualGroupedMarginal.allowance A w ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    ∀ e ∈ graphEdges (graph A),
      ((family A w).countP (fun cut => decide (e ∈ cut)) : ℝ≥0) ≤
        (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  intro e actual
  have lifted : (2 : ℝ≥0)*ActualGroupedMarginal.allowance A w ≤
      (ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0) := by exact_mod_cast fits
  exact (family_marginal A w le_rfl e actual).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lifted bot_le) bot_le)

theorem family_linear_at_original_factor (A : Adjacency n) (w : Weights n)
    (vertices : 4 ≤ n) (large : 1 < totalEdgeWeight (graph A) (weights w))
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n)
    (allowance : ActualGroupedMarginal.allowance A w ≤ 1) :
    (family A w).length ≤ 2*n ∧
      (∀ X ∈ family A w, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X
        (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A),
        ((family A w).countP (fun cut => decide (e ∈ cut)) : ℝ≥0) ≤
          (family A w).length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  obtain ⟨_,short,separates⟩ := family_spec A w
  have original := ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt vertices large
  exact ⟨short.trans (Nat.mul_le_mul_left 2 support),separates,
    family_original_factor A w ((Nat.mul_le_mul_left 2 allowance).trans original)⟩

end DirectedFlowCutGap.CompactGroupedSupport
