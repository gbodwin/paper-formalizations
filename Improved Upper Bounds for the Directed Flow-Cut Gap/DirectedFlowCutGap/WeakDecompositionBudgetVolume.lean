import DirectedFlowCutGap.WeakDecompositionCriticalBudgets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The factor-scaled exceptional windows have geometrically decreasing
length bounds on every bounded total-weight interval. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open MeasureTheory

noncomputable section

private def cappedWindow (n precision level : ℕ) (cap : ℝ≥0) : Set ℝ :=
  Set.Icc ((criticalFactorBudget n level / budgetScale precision : ℝ≥0) : ℝ)
    (min (criticalFactorBudget n level : ℝ) (cap : ℝ))

/-- The same cover works for every graph at the given vertex count. -/
def exceptionalBudgetCover (n multiplier offset : ℕ) (cap : ℝ≥0) : Set ℝ :=
  ⋃ i ∈ Finset.range ((n-1).log2+1-offset),
    cappedWindow n (2^i*multiplier) (i+offset) cap

private theorem cappedWindow_volume {n precision level : ℕ} (positive : 0 < precision) (cap : ℝ≥0) :
    volume (cappedWindow n precision level cap) ≤ ENNReal.ofReal ((cap : ℝ)/precision) := by
  let threshold := criticalFactorBudget n level
  let start : ℝ := ((threshold / budgetScale precision : ℝ≥0) : ℝ)
  have multiplier : (0 : ℝ) < (precision : ℝ) := by exact_mod_cast positive
  have width : (threshold : ℝ) - start = start / (precision : ℝ) := by
    rw [criticalFactorWindow_width positive]
    dsimp only [start]
    simp only [NNReal.coe_div,budgetScale,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    field_simp
    rfl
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

/-- With the leading horizon multiplied by a positive integer, the total
length of the possible exception set in `[0,B]` is at most `2B` divided
by that multiplier. The estimate is uniform in the vertex count. -/
theorem exceptionalBudgetCover_volume {n multiplier offset : ℕ} (positive : 0 < multiplier) (cap : ℝ≥0) :
    volume (exceptionalBudgetCover n multiplier offset cap) ≤ ENNReal.ofReal (2*(cap : ℝ)/multiplier) := by
  let count := (n-1).log2+1-offset
  let coefficient := (cap : ℝ)/(multiplier : ℝ)
  have nonnegative : 0 ≤ coefficient := by positivity
  let decays := fun i : ℕ => coefficient*(1/(2 : ℝ))^i
  have oneWindow (i : ℕ) :
      volume (cappedWindow n (2^i*multiplier) (i+offset) cap) ≤ ENNReal.ofReal (decays i) := by
    have term := cappedWindow_volume (n := n) (level := i+offset)
      (Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) i) positive) cap
    have scaled : (cap : ℝ) / ((2^i*multiplier : ℕ) : ℝ) = decays i := by
      simp only [decays,coefficient,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,one_mul,
        mul_inv_rev,inv_pow]
      ring
    rwa [scaled] at term
  calc
    volume (exceptionalBudgetCover n multiplier offset cap) ≤
        ∑ i ∈ Finset.range count, volume (cappedWindow n (2^i*multiplier) (i+offset) cap) :=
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
    change (totalEdgeWeight G w : ℝ) ∈ cappedWindow n (2^(level-offset)*multiplier) (index+offset) cap
    rw [level_eq]
    exact ⟨by exact_mod_cast interval.1,le_min (by exact_mod_cast interval.2) (by exact_mod_cast bounded)⟩
  · exact good

end

end DirectedFlowCutGap.ExactFlowCutGap
