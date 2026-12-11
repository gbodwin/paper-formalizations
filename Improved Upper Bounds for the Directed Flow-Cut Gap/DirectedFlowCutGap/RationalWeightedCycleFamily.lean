import DirectedFlowCutGap.WeightedCycleThresholdCut

/-! A rational cycle can be expanded to the next integer total before
using the aligned prefix sampler. The resulting list is checked against
the original, unscaled threshold demands and original edge weights. -/
namespace DirectedFlowCutGap.RationalWeightedCycleFamily

open scoped NNReal NNRat BigOperators
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle)
open WeightedCycleThresholdCut (mass scaledWeight shortFamily)

def total {n : ℕ} (weights : Fin n → ℚ≥0) : ℚ≥0 := ∑ i, weights i

def scale {n : ℕ} (weights : Fin n → ℚ≥0) : ℚ≥0 := (⌈total weights⌉₊ : ℚ≥0)/total weights

theorem scale_bounds {n : ℕ} (weights : Fin n → ℚ≥0) (large : 1 ≤ total weights) :
    1 ≤ scale weights ∧ scale weights ≤ 2 := by
  have positive := zero_lt_one.trans_le large
  constructor
  · rw [scale,le_div_iff₀ positive,one_mul]
    exact Nat.le_ceil _
  · rw [scale,div_le_iff₀ positive]
    calc
      _ ≤ total weights+1 := (Nat.ceil_lt_add_one (show 0 ≤ total weights from zero_le)).le
      _ ≤ total weights+total weights := add_le_add (le_refl (total weights)) large
      _ = 2*total weights := (two_mul _).symm

private def normalized {n : ℕ} (weights : Fin n → ℚ≥0) (i : Fin n) : ℚ≥0 := scale weights*weights i

private theorem normalized_sum {n : ℕ} (weights : Fin n → ℚ≥0) (positive : 0 < total weights) :
    (∑ i, normalized weights i) = (⌈total weights⌉₊ : ℚ≥0) := by
  simp only [normalized,← Finset.mul_sum]
  change scale weights*total weights = _
  unfold scale
  exact div_mul_cancel₀ _ positive.ne'

private def packed {n : ℕ} (weights : Fin n → ℚ≥0) : ℕ × (Fin n → ℕ) :=
  let exactWeights := normalized weights
  let denominator := ∏ i, (exactWeights i).den
  (denominator,fun i => (denominator/(exactWeights i).den)*(exactWeights i).num)

private theorem packed_den_pos {n : ℕ} (weights : Fin n → ℚ≥0) : 0 < (packed weights).1 := by
  change 0 < ∏ i : Fin n, (normalized weights i).den
  exact Finset.prod_pos fun i _ => (normalized weights i).den_pos

private theorem packed_count {n : ℕ} (weights : Fin n → ℚ≥0) (i : Fin n) :
    ((packed weights).2 i : ℚ≥0) = (packed weights).1 * normalized weights i := by
  let denominator := (packed weights).1
  let q := normalized weights i
  have divides : q.den ∣ denominator :=
    Finset.dvd_prod_of_mem (fun j => (normalized weights j).den) (Finset.mem_univ i)
  have factored : (denominator : ℚ≥0) = ((denominator/q.den : ℕ) : ℚ≥0)*q.den := by
    exact_mod_cast (Nat.div_mul_cancel divides).symm
  change (((denominator/q.den)*q.num : ℕ) : ℚ≥0) = (denominator : ℚ≥0)*q
  rw [factored,Nat.cast_mul,mul_assoc,NNRat.den_mul_eq_num]

private theorem packed_aligned {n : ℕ} [NeZero n] (weights : Fin n → ℚ≥0) (positive : 0 < total weights) :
    (packed weights).1 ∣ mass (packed weights).2 n := by
  refine ⟨⌈total weights⌉₊,?_⟩
  have circular : mass (packed weights).2 n = ∑ i, (packed weights).2 i := by
    unfold mass
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => (packed weights).2 (Fin.ofNat n j)) n]
    congr 1
    funext i
    rw [show Fin.ofNat n i.val = i by apply Fin.ext; simp]
  have aligned : (mass (packed weights).2 n : ℚ≥0) = (packed weights).1*(⌈total weights⌉₊ : ℚ≥0) := by
    rw [circular,Nat.cast_sum]
    simp only [packed_count,← Finset.mul_sum,normalized_sum weights positive]
  exact_mod_cast aligned

private theorem packed_weight {n : ℕ} (weights : Fin n → ℚ≥0) (e : Fin n × Fin n) :
    scaledWeight (packed weights).2 (packed weights).1 e =
      (scale weights : ℝ≥0)*(weights e.1 : ℝ≥0) := by
  have same : ((packed weights).2 e.1 : ℚ≥0)/(packed weights).1 = normalized weights e.1 :=
    (div_eq_iff (by exact_mod_cast (packed_den_pos weights).ne')).2
      ((packed_count weights e.1).trans (mul_comm _ _))
  have lifted := congrArg (fun q : ℚ≥0 => (q : ℝ≥0)) same
  simpa only [scaledWeight,normalized,NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul] using lifted

def family {n : ℕ} [NeZero n] (weights : Fin n → ℚ≥0) : List (Finset (Fin n × Fin n)) :=
  if total weights < 1 then [∅]
  else
    let stored := packed weights
    shortFamily stored.2 stored.1

theorem family_horizon {n : ℕ} [NeZero n] (weights : Fin n → ℚ≥0) :
    0 < (family weights).length ∧ (family weights).length ≤ 2*(n+1) := by
  unfold family
  split
  · simp only [List.length_cons,List.length_nil,Nat.zero_add]
    omega
  · exact WeightedCycleThresholdCut.short_horizon _ (packed_den_pos weights)

def originalWeight {n : ℕ} (weights : Fin n → ℚ≥0) (e : Fin n × Fin n) : ℝ≥0 := weights e.1

private theorem path_weight_le_total {n : ℕ} [NeZero n] (weights : Fin n → ℚ≥0) {s t : Fin n}
    (p : SimplePath (cycle n) s t) : p.edgeWeight (originalWeight weights) ≤ (total weights : ℝ≥0) := by
  have all : ∑ e ∈ graphEdges (cycle n), originalWeight weights e = (total weights : ℝ≥0) := by
    rw [graphEdges_cycle,Finset.sum_map,total,NNRat.cast_sum]
    rfl
  rw [← all,SimplePath.edgeWeight]
  exact Finset.sum_le_sum_of_subset p.edges_subset_graphEdges

theorem family_valid {n : ℕ} [NeZero n] (weights : Fin n → ℚ≥0)
    {X : Finset (Fin n × Fin n)} (included : X ∈ family weights) :
    X ⊆ graphEdges (cycle n) ∧ IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n) (originalWeight weights)) := by
  unfold family at included
  split at included
  · rename_i small
    have empty := List.mem_singleton.mp included
    subst X
    refine ⟨Finset.empty_subset _,fun s t demand p => ?_⟩
    have forced := (coe_le_edgeDistance_iff _ _ s t 1).mp demand p
    have bound := forced.trans (path_weight_le_total weights p)
    have tooLight : (total weights : ℝ≥0) < 1 := by exact_mod_cast small
    exact (not_le_of_gt tooLight bound).elim
  · rename_i large
    have above : 1 ≤ total weights := le_of_not_gt large
    have positive : 0 < total weights := zero_lt_one.trans_le above
    have ⟨actual,valid⟩ := WeightedCycleThresholdCut.short_valid _ (packed_den_pos weights)
      (packed_aligned weights positive) included
    refine ⟨actual,fun s t demand p => valid s t ((coe_le_edgeDistance_iff _ _ s t 1).mpr ?_) p⟩
    intro q
    have original := (coe_le_edgeDistance_iff _ _ s t 1).mp demand q
    refine original.trans (Finset.sum_le_sum fun e _ => ?_)
    rw [packed_weight]
    exact le_mul_of_one_le_left' (by exact_mod_cast (scale_bounds weights above).1)

theorem family_marginal {n : ℕ} [NeZero n] (weights : Fin n → ℚ≥0) (i : Fin n) :
    ((family weights).countP (fun X => decide (arc i ∈ X)) : ℝ≥0)/(family weights).length ≤
      4*(weights i : ℝ≥0) := by
  unfold family
  split
  · simp
  · rename_i large
    have above : 1 ≤ total weights := le_of_not_gt large
    have positive : 0 < total weights := zero_lt_one.trans_le above
    have bound := WeightedCycleThresholdCut.short_marginal _ (packed_den_pos weights) (packed_aligned weights positive) i
    dsimp only at bound
    rw [packed_weight] at bound
    simp only [arc] at bound
    have scaleLe : (scale weights : ℝ≥0) ≤ 2 := by exact_mod_cast (scale_bounds weights above).2
    refine bound.trans ?_
    calc
      _ ≤ 2*(2*(weights i : ℝ≥0)) := by gcongr
      _ = _ := by ring

end DirectedFlowCutGap.RationalWeightedCycleFamily
