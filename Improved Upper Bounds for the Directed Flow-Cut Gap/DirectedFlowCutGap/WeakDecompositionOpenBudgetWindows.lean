import DirectedFlowCutGap.WeakDecompositionBudgetVolume
import DirectedFlowCutGap.ExactEdgeFactorRightStability

/-! A possible exception to the factor-scaled horizon must lie strictly
below the first budget permitting an integer factor above a dyadic level. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open MeasureTheory

noncomputable section

/-- Infimum of budgets whose factor strictly exceeds the given dyadic level. -/
def strictCriticalFactorBudget (n level : ℕ) : ℝ≥0 := sInf {U : ℝ≥0 | 2^level < efg n U}

private theorem budgetScale_eq {k : ℕ} (positive : 0 < k) : budgetScale k = 1 + (k : ℝ≥0)⁻¹ := by
  have nz : (k : ℝ≥0) ≠ 0 := by exact_mod_cast positive.ne'
  unfold budgetScale
  field_simp

private theorem scale_antitone {j k : ℕ} (positive : 0 < j) (order : j ≤ k) :
    budgetScale k ≤ budgetScale j := by
  rw [budgetScale_eq (positive.trans_le order),budgetScale_eq positive]
  have jPos : (0 : ℝ≥0) < (j : ℝ≥0) := by exact_mod_cast positive
  have jk : (j : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast order
  exact add_le_add_right (inv_anti₀ jPos jk) 1

theorem factor_scaled_exceptional_open_window {n multiplier offset : ℕ} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) (offsetPositive : 0 < offset) {W : ℝ≥0} (unit : 1 ≤ W)
    (exceptional : 2^offset * efg n W < efg n (budgetScale (efg n W * multiplier) * W)) :
    ∃ level : ℕ, offset ≤ level ∧ level ≤ (n-1).log2 ∧
      W ∈ Set.Ico (strictCriticalFactorBudget n level / budgetScale (2^(level-offset)*multiplier))
        (strictCriticalFactorBudget n level) := by
  let a := efg n W
  let level := a.log2+offset
  let j := 2^a.log2*multiplier
  let k := a*multiplier
  have verticesPositive : 0 < n := by omega
  have active : 0 < a := efg_pos_of_big_budget vertices unit
  obtain ⟨lower,upper⟩ := (Nat.log2_eq_iff active.ne').mp (show a.log2 = a.log2 from rfl)
  have small : a < 2^level := upper.trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp only [level]; omega))
  have high : 2^level < efg n (budgetScale k * W) := by
    calc
      2^level = 2^offset * 2^a.log2 := by simp only [level,pow_add,Nat.mul_comm]
      _ ≤ 2^offset * a := Nat.mul_le_mul_left _ lower
      _ < _ := exceptional
  let S := {U : ℝ≥0 | 2^level < efg n U}
  have present : budgetScale k * W ∈ S := high
  have index : level ≤ (n-1).log2 :=
    (Nat.le_log2 (by omega : n-1 ≠ 0)).mpr (high.le.trans (efg_le_path_length n _))
  obtain ⟨δ,δpos,stable⟩ := efg_right_stable_succ verticesPositive W
  have gap : W+δ ≤ strictCriticalFactorBudget n level := by
    apply le_csInf (Set.nonempty_of_mem present)
    intro U belongs
    by_contra! contradiction
    have bound : efg n U ≤ a+1 := stable U contradiction.le
    exact (not_lt_of_ge (bound.trans small)) belongs
  have above : strictCriticalFactorBudget n level ≤ budgetScale k * W :=
    csInf_le (show BddBelow S from ⟨0,fun _ _ => bot_le⟩) present
  have scalePositive : 0 < budgetScale k := by
    rw [budgetScale_eq (Nat.mul_pos active positive)]
    positivity
  have jPos : 0 < j := Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) positive
  have fits : j ≤ k := Nat.mul_le_mul_right _ lower
  have left : strictCriticalFactorBudget n level / budgetScale j ≤ strictCriticalFactorBudget n level / budgetScale k :=
    div_le_div_of_nonneg_left bot_le scalePositive (scale_antitone jPos fits)
  refine ⟨level,by dsimp only [level]; omega,index,?_⟩
  rw [show level-offset = a.log2 by dsimp only [level]; omega]
  refine ⟨left.trans ((div_le_iff₀ scalePositive).mpr ?_), (lt_add_of_pos_right W δpos).trans_le gap⟩
  rwa [mul_comm]

theorem edge_uniform_outside_strictCriticalWindows {n multiplier offset : ℕ} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) (offsetPositive : 0 < offset) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (outside : ∀ level, offset ≤ level → level ≤ (n-1).log2 →
      totalEdgeWeight G w ∉ Set.Ico
        (strictCriticalFactorBudget n level / budgetScale (2^(level-offset)*multiplier))
        (strictCriticalFactorBudget n level)) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        8 * (2 : ℝ)^offset * (efg n W : ℝ) * (w e : ℝ) := by
  let W := totalEdgeWeight G w
  by_cases small : W < 1
  · refine ⟨fun _ => ∅, fun _ => ⟨Finset.empty_subset _,TinyEdgePreprocessing.empty_cut_of_total_lt_one G w small⟩,?_⟩
    intro e
    simp
    positivity
  · have compare : efg n (budgetScale (efg n W * multiplier) * W) ≤ 2^offset * efg n W := by
      by_contra! exceptional
      obtain ⟨level,lo,hi,window⟩ := factor_scaled_exceptional_open_window vertices positive offsetPositive
        (le_of_not_gt small) exceptional
      exact outside level lo hi window
    have bound := (efg_mono_weight (by omega : 0 < n)
      (budgetReweight_total (efg n W * multiplier) G w)).trans compare
    have accepted := edge_uniform_actual_factor_scale_with_slack vertices positive
      (pow_pos (by decide : 0 < (2 : ℕ)) offset) G w bound
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using accepted

/-- The possible exceptions in the given bounded interval, with the top
endpoint of each strict-factor window excluded. -/
def strictExceptionalBudgetCover (n multiplier offset : ℕ) (cap : ℝ≥0) : Set ℝ :=
  ⋃ i ∈ Finset.range ((n-1).log2+1-offset),
    Set.Ico ((strictCriticalFactorBudget n (i+offset) / budgetScale (2^i*multiplier) : ℝ≥0) : ℝ)
      (strictCriticalFactorBudget n (i+offset) : ℝ) ∩ Set.Iic (cap : ℝ)

theorem strictExceptionalBudgetCover_volume {n multiplier offset : ℕ} (positive : 0 < multiplier) (cap : ℝ≥0) :
    volume (strictExceptionalBudgetCover n multiplier offset cap) ≤ ENNReal.ofReal (2*(cap : ℝ)/multiplier) := by
  refine (measure_mono ?_).trans
    (finite_budget_windows_volume positive cap ((n-1).log2+1-offset) (fun i => strictCriticalFactorBudget n (i+offset)))
  intro x member
  obtain ⟨i, member⟩ := Set.mem_iUnion.mp member
  obtain ⟨index, window, within⟩ := Set.mem_iUnion.mp member
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨index,window.1,le_min window.2.le within⟩⟩

theorem edge_uniform_outside_strictExceptionalBudgetCover {n multiplier offset : ℕ} (vertices : 2 ≤ n)
    (positive : 0 < multiplier) (offsetPositive : 0 < offset) (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cap : ℝ≥0) (bounded : totalEdgeWeight G w ≤ cap)
    (outside : (totalEdgeWeight G w : ℝ) ∉ strictExceptionalBudgetCover n multiplier offset cap) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        8 * (2 : ℝ)^offset * (efg n W : ℝ) * (w e : ℝ) := by
  apply edge_uniform_outside_strictCriticalWindows vertices positive offsetPositive G w
  intro level lower upper found
  apply outside
  let i := level-offset
  have index : i ∈ Finset.range ((n-1).log2+1-offset) := by
    rw [Finset.mem_range]
    omega
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨index,?_⟩⟩
  rw [Nat.sub_add_cancel lower]
  exact ⟨⟨by exact_mod_cast found.1,by exact_mod_cast found.2⟩,by exact_mod_cast bounded⟩

end

end DirectedFlowCutGap.ExactFlowCutGap
