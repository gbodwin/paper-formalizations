import DirectedFlowCutGap.ShortFamilyOriginalFactor

/-! Keep the first successful discount. If all candidates fail,
the flat matrix still preserves every demand and is pointwise
no larger than clipped doubling. -/
namespace DirectedFlowCutGap.TotalDiscountWeights

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal)
open RationalExactEdgeOracle (Edge)
open DiscountPreparation (prepare prepare_eq ready output)
open RationalVertexDiscount (matrix matrix_eq)
open VertexDiscountPaths (floorAt discount)
open VertexDiscountFamily (flat twice_floor)
open ExactFlowCutGap (clippedWeight)
open RationalTunableEdgeFamily (originalTotal_value)

variable {n : ℕ}

def select (A : Adjacency n) (w : Weights n) : Weights n :=
  match prepare A w with
  | some q => q
  | none => matrix w

theorem no_larger (A : Adjacency n) (w : Weights n) :
    originalTotal A (select A w) ≤ originalTotal A (matrix w) := by
  rw [select,prepare_eq,AutomaticDistanceDiscount.choose]
  by_cases passed : RationalVertexDiscount.accept A w = true
  · rw [ite_eq_left passed]
    exact le_rfl
  · rw [ite_eq_right passed]
    have above : originalTotal A w < originalTotal A (matrix w) := by
      simpa only [RationalVertexDiscount.accept,decide_eq_true_eq,not_le] using passed
    cases hit : AutomaticDistanceDiscount.search A w with
    | none => exact le_rfl
    | some i =>
      have legal := AutomaticDistanceDiscount.found hit
      rw [RationalPotentialDiscount.accept,Bool.and_eq_true] at legal
      exact (of_decide_eq_true legal.2).trans above.le

theorem at_most_clipped (A : Adjacency n) (w : Weights n) :
    totalEdgeWeight (graph A) (weights (select A w)) ≤
      totalEdgeWeight (graph A) (clippedWeight (weights w)) := by
  have le := (NNRat.cast_le (K:=ℝ≥0)).mpr (no_larger A w)
  rw [originalTotal_value,originalTotal_value,matrix_eq] at le
  exact le.trans (VertexDiscountFamily.mass_le ..)

theorem at_most_original (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (ok : (AutomaticDistanceDiscount.choose A w).isSome = true) :
    totalEdgeWeight (graph A) (weights (select A w)) ≤ totalEdgeWeight (graph A) (weights w) := by
  have hit : (prepare A w).isSome = true := by simpa only [prepare_eq,Option.isSome_map]
  cases picked : prepare A w with
  | none => simp [picked] at hit
  | some q =>
    rw [select,picked,← originalTotal_value,← originalTotal_value]
    exact NNRat.cast_le.mpr (ready pos picked).total

theorem flat_bound (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) (weights (matrix w)) ∧
    ∀ e, weights (matrix w) e ≤ 2*weights w e ∧
      (0 < weights (matrix w) e → floorAt n ≤ weights (matrix w) e) := by
  rw [matrix_eq]
  constructor
  · apply VertexDiscountPaths.preserve
    simp only [flat,Pi.zero_apply,Finset.sum_const,mul_zero,add_zero,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_inv_cancel₀ (by exact_mod_cast pos.ne' : (n : ℝ≥0) ≠ 0)).le
  · apply VertexDiscountPaths.bounds pos
    intro e
    simp only [discount,flat,Pi.zero_apply,add_zero,← twice_floor]
    exact le_mul_of_one_le_left bot_le (by norm_num)

theorem properties (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    let q := select A w
    edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) (weights q) ∧
    ∀ e, weights q e ≤ 2*weights w e ∧ (0 < weights q e → floorAt n ≤ weights q e) := by
  rw [select]
  cases picked : prepare A w with
  | none => exact flat_bound pos A w
  | some q => exact ⟨(ready pos picked).keep,(ready pos picked).bound⟩

end DirectedFlowCutGap.TotalDiscountWeights
