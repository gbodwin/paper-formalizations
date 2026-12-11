import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded fractional selection of low-price arcs pays a quadratic mass
quota. The cardinality in the estimate counts only the candidate indices. -/
namespace DirectedFlowCutGap.FractionalThinningMass

open scoped BigOperators

variable {ι : Type}

noncomputable def fraction (rate weight : ℝ) : ℝ := rate*weight/(1+rate*weight)

theorem fraction_nonneg {rate weight : ℝ} (kr : 0 ≤ rate) (kw : 0 ≤ weight) : 0 ≤ fraction rate weight := by
  unfold fraction
  have h := mul_nonneg kr kw
  exact div_nonneg h (by linarith)

theorem fraction_le_one {rate weight : ℝ} (kr : 0 ≤ rate) (kw : 0 ≤ weight) : fraction rate weight ≤ 1 := by
  unfold fraction
  have h := mul_nonneg kr kw
  apply (div_le_iff₀ (by linarith : 0 < 1+rate*weight)).mpr
  linarith

theorem fraction_le_rate_mul {rate weight : ℝ} (kr : 0 ≤ rate) (kw : 0 ≤ weight) :
    fraction rate weight ≤ rate*weight := by
  unfold fraction
  have h := mul_nonneg kr kw
  exact (div_le_iff₀ (by linarith : 0 < 1+rate*weight)).mpr (by nlinarith)

theorem quota_met (items : Finset ι) (weight : ι → ℝ) {rate full quota cardCap : ℝ}
    (ratePos : 0 < rate) (fullPos : 0 < full) (weights : ∀ i ∈ items, 0 ≤ weight i)
    (half : full ≤ 2*∑ i ∈ items, weight i) (count : (items.card : ℝ) ≤ cardCap)
    (target : quota*(4*cardCap+2*rate*full) ≤ rate*full^2) :
    quota ≤ ∑ i ∈ items, weight i*fraction rate (weight i) := by
  let t := ∑ i ∈ items, weight i
  let D := ∑ i ∈ items, (1+rate*weight i)
  have tPos : 0 < t := by change full ≤ 2*t at half; linarith
  have Mnonneg : 0 ≤ cardCap := (Nat.cast_nonneg items.card).trans count
  have live : 0 < rate*t := mul_pos ratePos tPos
  have denom : D = items.card+rate*t := by
    simp only [D,t,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.mul_sum]
  have denomPos : 0 < D := by rw [denom]; positivity
  have capPos : 0 < 4*cardCap+2*rate*full := by positivity
  have shape : D ≤ cardCap+rate*t := by rw [denom]; linarith
  have square : full*full ≤ (2*t)*(2*t) := by
    exact mul_le_mul half half fullPos.le (by positivity)
  have scaledSquare := mul_le_mul_of_nonneg_right square Mnonneg
  have scaledHalf := mul_le_mul_of_nonneg_right half (show 0 ≤ rate*t*full by positivity)
  have enlarged := mul_le_mul_of_nonneg_left shape (sq_nonneg full)
  have compare : full^2*D ≤ t^2*(4*cardCap+2*rate*full) := by
    nlinarith only [enlarged,scaledSquare,scaledHalf]
  have ratio : rate*full^2/(4*cardCap+2*rate*full) ≤ rate*(t^2/D) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ capPos denomPos).mpr compare) ratePos.le
  have titu : t^2/D ≤ ∑ i ∈ items, (weight i)^2/(1+rate*weight i) :=
    Finset.sq_sum_div_le_sum_sq_div items weight (fun i member => by
      have nonneg := weights i member
      positivity)
  calc
    quota ≤ rate*full^2/(4*cardCap+2*rate*full) := (le_div_iff₀ capPos).mpr target
    _ ≤ rate*(t^2/D) := ratio
    _ ≤ rate*∑ i ∈ items, (weight i)^2/(1+rate*weight i) := mul_le_mul_of_nonneg_left titu ratePos.le
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold fraction
      ring

end DirectedFlowCutGap.FractionalThinningMass
