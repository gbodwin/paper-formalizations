import DirectedFlowCutGap.WeakDecompositionCriticalBudgets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The factor-scaled exceptional windows have geometrically decreasing
length bounds on every bounded total-weight interval. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open MeasureTheory

noncomputable section

/-- The inverse-scaled budget window truncated at the specified cap. -/
def cappedBudgetWindow (threshold : ℝ≥0) (precision : ℕ) (cap : ℝ≥0) : Set ℝ :=
  Set.Icc ((threshold / budgetScale precision : ℝ≥0) : ℝ) (min (threshold : ℝ) (cap : ℝ))

/-- The same cover works for every graph at the given vertex count. -/
def exceptionalBudgetCover (n multiplier offset : ℕ) (cap : ℝ≥0) : Set ℝ :=
  ⋃ i ∈ Finset.range ((n-1).log2+1-offset),
    cappedBudgetWindow (criticalFactorBudget n (i+offset)) (2^i*multiplier) cap

private theorem cappedWindow_volume {precision : ℕ} (positive : 0 < precision) (threshold cap : ℝ≥0) :
    volume (cappedBudgetWindow threshold precision cap) ≤ ENNReal.ofReal ((cap : ℝ)/precision) := by
  let start : ℝ := ((threshold / budgetScale precision : ℝ≥0) : ℝ)
  have multiplier : (0 : ℝ) < (precision : ℝ) := by exact_mod_cast positive
  have width : (threshold : ℝ) - start = start / (precision : ℝ) := by
    rw [budgetScale_gap positive]
    dsimp only [start]
    simp only [NNReal.coe_div,budgetScale,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    field_simp
  change volume (Set.Icc start (min (threshold : ℝ) (cap : ℝ))) ≤ _
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  by_cases inside : start ≤ (cap : ℝ)
  · calc
      min (threshold : ℝ) (cap : ℝ) - start ≤ (threshold : ℝ) - start :=
        sub_le_sub_right (min_le_left ..) _
      _ = start / (precision : ℝ) := width
      _ ≤ (cap : ℝ) / (precision : ℝ) := div_le_div_of_nonneg_right inside multiplier.le
  · exact (sub_nonpos.mpr ((min_le_right ..).trans (le_of_not_ge inside))).trans (by positivity)

/-- The same volume estimate applies to any finite sequence of thresholds. -/
theorem finite_budget_windows_volume {multiplier : ℕ} (positive : 0 < multiplier) (cap : ℝ≥0)
    (count : ℕ) (threshold : ℕ → ℝ≥0) :
    volume (⋃ i ∈ Finset.range count, cappedBudgetWindow (threshold i) (2^i*multiplier) cap) ≤
      ENNReal.ofReal (2*(cap : ℝ)/multiplier) := by
  let coefficient := (cap : ℝ)/(multiplier : ℝ)
  have nonnegative : 0 ≤ coefficient := by positivity
  let decays := fun i : ℕ => coefficient*(1/(2 : ℝ))^i
  have oneWindow (i : ℕ) :
      volume (cappedBudgetWindow (threshold i) (2^i*multiplier) cap) ≤ ENNReal.ofReal (decays i) := by
    have term := cappedWindow_volume (Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) i) positive) (threshold i) cap
    have scaled : (cap : ℝ) / ((2^i*multiplier : ℕ) : ℝ) = decays i := by
      simp only [decays,coefficient,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,one_mul,
        mul_inv_rev,inv_pow]
      ring
    rwa [scaled] at term
  calc
    volume (⋃ i ∈ Finset.range count, cappedBudgetWindow (threshold i) (2^i*multiplier) cap) ≤
        ∑ i ∈ Finset.range count, volume (cappedBudgetWindow (threshold i) (2^i*multiplier) cap) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range count, ENNReal.ofReal (decays i) :=
      Finset.sum_le_sum fun i _ => oneWindow i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range count, decays i) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => by dsimp only [decays]; positivity)).symm
    _ ≤ ENNReal.ofReal (2*(cap : ℝ)/multiplier) := by
      apply ENNReal.ofReal_le_ofReal
      simp only [decays,← Finset.mul_sum]
      calc
        coefficient * (∑ i ∈ Finset.range count, (1/(2 : ℝ))^i) ≤ coefficient*2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le count) nonnegative
        _ = 2*(cap : ℝ)/multiplier := by dsimp only [coefficient]; ring

/-- With the leading horizon multiplied by a positive integer, the total
length of the possible exception set in `[0,B]` is at most `2B` divided
by that multiplier. The estimate is uniform in the vertex count. -/
theorem exceptionalBudgetCover_volume {n multiplier offset : ℕ} (positive : 0 < multiplier) (cap : ℝ≥0) :
    volume (exceptionalBudgetCover n multiplier offset cap) ≤ ENNReal.ofReal (2*(cap : ℝ)/multiplier) :=
  finite_budget_windows_volume positive cap _ (fun i => criticalFactorBudget n (i+offset))

theorem edge_uniform_outside_exceptionalBudgetCover {n multiplier offset : ℕ}
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (slack : 0 < offset)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (cap : ℝ≥0)
    (bounded : totalEdgeWeight G w ≤ cap)
    (outside : (totalEdgeWeight G w : ℝ) ∉ exceptionalBudgetCover n multiplier offset cap) :
    let W := totalEdgeWeight G w
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        8 * (2 : ℝ)^offset * (efg n W : ℝ) * (w e : ℝ) := by
  obtain ⟨level,lower,upper,interval⟩ | good :=
    edge_uniform_factor_scaled_or_slack_window vertices positive slack G w
  · exfalso
    apply outside
    let index := level-offset
    have found : index ∈ Finset.range ((n-1).log2+1-offset) := by
      rw [Finset.mem_range]
      omega
    have level_eq : index+offset = level := Nat.sub_add_cancel lower
    refine Set.mem_iUnion.mpr ⟨index,Set.mem_iUnion.mpr ⟨found,?_⟩⟩
    change (totalEdgeWeight G w : ℝ) ∈
      cappedBudgetWindow (criticalFactorBudget n (index+offset)) (2^(level-offset)*multiplier) cap
    rw [level_eq]
    exact ⟨by exact_mod_cast interval.1,le_min (by exact_mod_cast interval.2) (by exact_mod_cast bounded)⟩
  · exact good

end

end DirectedFlowCutGap.ExactFlowCutGap
