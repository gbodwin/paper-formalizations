import DirectedFlowCutGap.DistancePotentialCover
import DirectedFlowCutGap.RationalFactorTunedResidual

/-! Remove deterministically affordable arcs before building the grouped aligned family. -/
namespace DirectedFlowCutGap.PaidResidualAlignedFamily

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge arcSet_value)
open RationalCheckedCorridorFamily (lowerFactor lowerFactor_le)
open RationalFactorTunedResidual (paidEdges)
open HeavyResidualSurplusQuota (remove join_good)
open ExactFlowCutGap (efg)

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  let paid := paidEdges A w (lowerFactor n (originalTotal A w))
  (DistancePotentialCover.Grouped.checkedAlignedAtOriginal (remove A paid) A w).map
    (fun cuts => cuts.map (fun X => X ∪ paid))

theorem build_sound {n : Nat} (A : Adjacency n) (w : Weights n)
    {cuts : List (Finset (Edge n))} (accepted : build A w = some cuts) :
    cuts.length = n+1 ∧ (∀ X ∈ cuts, Good A w X) ∧
      ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (n+1 : Nat)*(8*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0))*weights w e := by
  let lower := lowerFactor n (originalTotal A w)
  let paid := paidEdges A w lower
  let retained := remove A paid
  have actualPaid : paid ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  change (DistancePotentialCover.Grouped.checkedAlignedAtOriginal retained A w).map
    (fun rows => rows.map (fun X => X ∪ paid)) = some cuts at accepted
  obtain ⟨rows,retainedChosen,rfl⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨length,valid,marginal⟩ := DistancePotentialCover.Grouped.checkedAlignedAtOriginal_sound
    retained A w retainedChosen
  refine ⟨by simpa only [List.length_map] using length, ?_, ?_⟩
  · intro X listed
    obtain ⟨Y,member,rfl⟩ := List.mem_map.mp listed
    exact join_good A w paid Y actualPaid (valid Y member)
  · intro e actual
    by_cases heavy : e ∈ paid
    · have allowed : (1 : ℚ≥0) ≤ 8 * (lower : ℚ≥0) * originalWeight A w e := (Finset.mem_filter.mp heavy).2
      have weight : (originalWeight A w e : ℝ≥0) = weights w e :=
        (originalWeight_eq A w e).trans (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual))
      have cap : (1 : ℝ≥0) ≤ 8 * (lower : ℝ≥0) * weights w e := by
        rw [← weight]
        exact_mod_cast allowed
      have lowerBound := lowerFactor_le n (originalTotal A w)
      rw [RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast] at lowerBound
      have capacity : (1 : ℝ≥0) ≤
          8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0) * weights w e :=
        cap.trans (by gcongr)
      have count : ((rows.map (fun X => X ∪ paid)).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤ (n+1 : Nat) := by
        rw [← length, ← List.length_map (f := fun X => X ∪ paid)]
        exact_mod_cast List.countP_le_length (l := rows.map (fun X => X ∪ paid)) (p := fun X => decide (e ∈ X))
      refine count.trans ?_
      calc
        ((n+1 : Nat) : ℝ≥0) ≤ (n+1 : Nat) *
            (8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0) * weights w e) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left capacity
            (by positivity : (0 : ℝ≥0) ≤ ((n+1 : Nat) : ℝ≥0))
        _ = _ := by ring
    · simp only [List.countP_map, Function.comp_def, Finset.mem_union, heavy, or_false]
      by_cases retainedArc : e ∈ graphEdges (graph retained)
      · exact marginal e retainedArc
      · have zero : rows.countP (fun X => decide (e ∈ X)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro X listed
          simp only [decide_eq_true_eq]
          exact fun member => retainedArc ((valid X listed).1 member)
        rw [zero, Nat.cast_zero]
        exact zero_le

end DirectedFlowCutGap.PaidResidualAlignedFamily
