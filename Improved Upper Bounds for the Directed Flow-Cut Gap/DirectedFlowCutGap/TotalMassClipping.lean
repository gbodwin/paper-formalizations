import DirectedFlowCutGap.RationalClippedThresholdComplete
import DirectedFlowCutGap.RationalPositiveArcEdgeFamily

/-! A clipping threshold from the original total and the number of
positive arcs. The certificate needs no chosen path or span. -/
namespace DirectedFlowCutGap.TotalMassClipping

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal)
open RationalTunableEdgeFamily (originalTotal_value)
open RationalPositiveArcEdgeFamily (positiveArcs positiveArcs_mem count count_positive)
open RationalQuadraticCorridorGuard (corridorAdjacency clippedGuard clippedGuard_of_rational_threshold
  corridor_original_weight_le)
open ExactFlowCutGap (budgetReweight reweighted_excess_le)

def numerator (a : ℕ) (W : ℚ≥0) := 2*(a : ℚ≥0)*W-1

def threshold (a C : ℕ) (W : ℚ≥0) : ℚ≥0 := numerator a W / ((a : ℚ≥0)*C)

theorem numerator_cast {a : ℕ} {W : ℚ≥0} (pos : 0 < a) (unit : 1 ≤ W) :
    (numerator a W : ℝ) = 2*(a : ℝ)*(W : ℝ)-1 := by
  have one : (1 : ℚ≥0) ≤ a := by exact_mod_cast pos
  have big : (1 : ℚ≥0) ≤ 2*(a : ℚ≥0)*W :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) one) unit
  have add : numerator a W + 1 = 2*(a : ℚ≥0)*W := tsub_add_cancel_of_le big
  have real := congrArg (fun q : ℚ≥0 => (q : ℝ)) add
  push_cast at real
  linarith

theorem mass_lower {ι : Type} (K : Finset ι) (q : ι → ℝ≥0) {C : ℕ} {t W : ℝ}
    (positive : 0 ≤ t) (support : (K.filter fun e => 0 < q e).card ≤ C)
    (enough : W ≤ ∑ e ∈ K, (q e : ℝ)) :
    t*W - (C : ℝ)*(t^2/4) ≤ ∑ e ∈ K, (q e : ℝ)*min t (q e : ℝ) := by
  let S := K.filter fun e => 0 < q e
  have same : (∑ e ∈ S, (q e : ℝ)) = ∑ e ∈ K, (q e : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro e here missing
    have nonpos : ¬0 < q e := fun h => missing (Finset.mem_filter.mpr ⟨here,h⟩)
    rw [le_antisymm (le_of_not_gt nonpos) bot_le,NNReal.coe_zero]
  have size : (S.card : ℝ) ≤ C := by exact_mod_cast support
  calc
    _ ≤ t*(∑ e ∈ S, (q e : ℝ)) - (S.card : ℝ)*(t^2/4) :=
      sub_le_sub (mul_le_mul_of_nonneg_left (enough.trans_eq same.symm) positive)
        (mul_le_mul_of_nonneg_right size (by positivity))
    _ = ∑ e ∈ S, (t*(q e : ℝ)-t^2/4) := by
      rw [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ e ∈ S, (q e : ℝ)*min t (q e : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      rcases le_total t (q e : ℝ) with high | low
      · rw [min_eq_left high]
        nlinarith [sq_nonneg t]
      · rw [min_eq_right low]
        nlinarith [sq_nonneg ((q e : ℝ) - t/2)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun e _ _ => mul_nonneg (q e).coe_nonneg (le_min positive (q e).coe_nonneg))

private theorem affordable {a C m : ℕ} {W : ℚ≥0} (pos : 0 < a) (cells : 0 < C)
    (positive : 0 < m) (unit : 1 ≤ W)
    (bound : 2*(W : ℝ)*C ≤ (2*(a : ℝ)*(W : ℝ)-1)^2*m) :
    let t : ℝ := threshold a C W
    (W : ℝ) / ((a*m : ℕ) : ℝ) + t ≤ 2*(a : ℝ)*(t*(W : ℝ)-(C : ℝ)*(t^2/4)) := by
  let d := 2*(a : ℝ)*(W : ℝ)-1
  let height := d^2 / (2*(a : ℝ)*C)
  have ar : (0 : ℝ) < a := by exact_mod_cast pos
  have cr : (0 : ℝ) < C := by exact_mod_cast cells
  have room : (W : ℝ) / ((a*m : ℕ) : ℝ) ≤ height := by
    unfold height d
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left bound ar.le]
  dsimp only
  refine (add_le_add_left room _).trans_eq ?_
  simp only [threshold,NNRat.cast_div,NNRat.cast_mul,NNRat.cast_natCast,numerator_cast pos unit]
  dsimp [height,d]
  field_simp
  ring

private theorem support_le {n : ℕ} (A : Adjacency n) (w : Weights n) (a k : ℕ) :
    ((graphEdges (graph (corridorAdjacency A w a))).filter
      fun e => 0 < budgetReweight k (weights w) e).card ≤ count A w := by
  refine (Finset.card_le_card ?_).trans (le_max_right 1 (positiveArcs A w).card)
  intro e present
  obtain ⟨kept,live⟩ := Finset.mem_filter.mp present
  rw [RationalQuadraticCorridorGuard.corridorAdjacency_graph,
    RationalQuadraticCorridorGuard.lightAdjacency_graph] at kept
  apply (positiveArcs_mem A w e).mpr
  refine ⟨(mem_graphEdges _ _).mpr ((mem_graphEdges _ _).mp kept).1.1,?_⟩
  by_contra! zero
  have eq : weights w e = 0 := le_antisymm zero bot_le
  simp [budgetReweight,eq] at live

/-- The original positive support suffices uniformly over all trial corridors. -/
theorem clipped_of_mass {n a m : ℕ} (A : Adjacency n) (w : Weights n) (pos : 0 < a)
    (positive : 0 < m) (unit : 1 ≤ originalTotal A w)
    (bound : 2*(originalTotal A w : ℝ)*count A w ≤
      (2*(a : ℝ)*(originalTotal A w : ℝ)-1)^2*m) :
    clippedGuard A w a m = true := by
  let H := graph (corridorAdjacency A w a)
  let q := budgetReweight (a*m) (weights w)
  let W := originalTotal A w
  let U := totalEdgeWeight H q
  let T := threshold a (count A w) W
  have real : (W : ℝ) = (totalEdgeWeight (graph A) (weights w) : ℝ) :=
    congrArg ((↑) : ℝ≥0 → ℝ) (originalTotal_value A w)
  by_cases under : (U : ℝ) ≤ (W : ℝ)
  · apply clippedGuard_of_rational_threshold pos A w unit 0
    dsimp only
    rw [← real]
    have slack : (U : ℝ) - (W : ℝ) + ((0 : ℚ≥0) : ℝ) ≤ 0 := by
      rw [NNRat.cast_zero]; linarith
    exact slack.trans (mul_nonneg (by positivity) (Finset.sum_nonneg
      (fun _ _ => mul_nonneg (by positivity) (le_min (by positivity) (by positivity)))))
  apply clippedGuard_of_rational_threshold pos A w unit T
  dsimp only
  rw [← real]
  have enough : (W : ℝ) ≤ ∑ e ∈ graphEdges H, (q e : ℝ) := by
    rw [← NNReal.coe_sum]
    exact le_of_not_ge under
  have mass := mass_lower (graphEdges H) q (NNRat.cast_nonneg T)
    (support_le A w a (a*m)) enough
  have excess := reweighted_excess_le (Nat.mul_pos pos positive) H (weights w)
    (corridor_original_weight_le (a := a) A w)
  rw [← real] at excess
  have cost := affordable pos (count_positive A w) positive unit bound
  exact (add_le_add_left excess (T : ℝ)).trans
    (cost.trans (mul_le_mul_of_nonneg_left mass (by positivity)))

/-- No factor or clipping witness is needed to compute this multiplier. -/
def multiplier {n : ℕ} (A : Adjacency n) (w : Weights n) : ℕ :=
  let W := originalTotal A w
  max 1 ⌈(2*W*count A w)/(numerator 1 W)^2⌉₊

theorem multiplier_pos {n : ℕ} (A : Adjacency n) (w : Weights n) : 0 < multiplier A w :=
  Nat.zero_lt_one.trans_le (le_max_left ..)

theorem clipped_auto {n a : ℕ} (A : Adjacency n) (w : Weights n) (pos : 0 < a)
    (unit : 1 ≤ originalTotal A w) : clippedGuard A w a (multiplier A w) = true := by
  let W := originalTotal A w
  let C := count A w
  let m := multiplier A w
  have one : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast unit
  have base : (numerator 1 W : ℝ) = 2*(W : ℝ)-1 := by
    simpa only [Nat.cast_one,mul_one] using numerator_cast (a := 1) (by decide) unit
  have posD : 0 < numerator 1 W := by
    have real : 0 < (numerator 1 W : ℝ) := by linarith
    exact_mod_cast real
  have ceil : (2*W*C)/(numerator 1 W)^2 ≤ (m : ℚ≥0) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have budget := (div_le_iff₀ (pow_pos posD 2)).mp ceil
  have cost : 2*(W : ℝ)*C ≤ (m : ℝ)*(numerator 1 W : ℝ)^2 := by exact_mod_cast budget
  have ar : (1 : ℝ) ≤ a := by exact_mod_cast pos
  have below : (numerator 1 W : ℝ) ≤ 2*(a : ℝ)*(W : ℝ)-1 := by
    rw [base]
    nlinarith [mul_le_mul_of_nonneg_right ar (NNRat.cast_nonneg W : (0 : ℝ) ≤ _)]
  apply clipped_of_mass A w pos (multiplier_pos A w) unit
  rw [mul_comm (m : ℝ)] at cost
  refine cost.trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNRat.cast_nonneg _) below _) (by positivity)

theorem multiplier_le {n : ℕ} (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w) :
    multiplier A w ≤ 2*count A w := by
  let W := originalTotal A w
  let C := count A w
  have cp := count_positive A w
  apply max_le (by omega)
  apply Nat.ceil_le.mpr
  have le : W ≤ numerator 1 W := by
    unfold numerator
    rw [Nat.cast_one,mul_one,two_mul]
    exact le_tsub_of_add_le_right (add_le_add_right unit W)
  have above : 1 ≤ numerator 1 W := unit.trans le
  have power : W ≤ (numerator 1 W)^2 := by
    rw [pow_two]
    exact le.trans (le_mul_of_one_le_right zero_le above)
  apply (div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one above) 2)).mpr
  push_cast
  calc
    _ = 2*(C : ℚ≥0)*W := by unfold W C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left power zero_le

theorem multiplier_dimension {n : ℕ} (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (vertices : 0 < n) : multiplier A w ≤ 2*(n*n) := by
  refine (multiplier_le A w unit).trans (Nat.mul_le_mul_left 2 ?_)
  apply max_le (Nat.mul_pos vertices vertices)
  have le := Finset.card_le_univ (positiveArcs A w)
  simpa only [Fintype.card_prod,Fintype.card_fin] using le

end DirectedFlowCutGap.TotalMassClipping
