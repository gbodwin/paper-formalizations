import LightEFTSpanners.CorrectedCutRepair

/-! Choosing the denominator of the slack so the repaired solution
is within one unit of the integer threshold. -/
namespace LightEFTSpanners.SeedBudget
open Finset SeedRounding Flow Raw SimpleGraph
variable {n k H T : ℕ} {G : SimpleGraph (V n)} [DecidableRel G.Adj]
  {E F : Finset (Key n)} {x : Key n → ℚ} {δ : ℚ} {w : Key n → ℕ} {e : Key n}

def precision (E : Finset (Key n)) (w : Key n → ℕ) (H : ℕ) :=
  1 + 2 * (H * paid w E) * allowance n

theorem precision_pos (E : Finset (Key n)) (w : Key n → ℕ) (H : ℕ) :
    0 < precision E w H := by unfold precision; omega

theorem price_increase (hd : 0 ≤ δ) (E F : Finset (Key n)) (w : Key n → ℕ)
    (H : ℕ) (x : Key n → ℚ) :
    remaining E F (rates w H) (repair x δ) ≤
      remaining E F (rates w H) x + (H * paid w E:ℕ) * (allowance n * δ) := by
  have h : ((H * paid w E : ℕ):ℚ) = ∑ e ∈ E, rates w H e := by
    simp [rates,paid,mul_sum]
  rw [h,sum_mul,remaining,remaining,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hp : 0 ≤ rates w H i := by unfold rates; positivity
  split
  · exact le_add_of_nonneg_right (mul_nonneg hp (by positivity))
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hp

theorem price_repair (h : Almost G k F x δ) (he : 1 ≤ 2*x e + δ)
    (hc : cost E w H F x ≤ (T:ℚ) + δ) (hd : δ = 1/(precision E w H:ℚ)) :
    Possible E (cuts G) k w H F e (T+1) := by
  have hp := precision_pos E w H
  have hz : 0 ≤ δ := by rw [hd]; positivity
  refine ⟨repair x δ,repair_feasible hz h,?_,?_⟩
  · rw [repair]
    rcases min_choice (1:ℚ) (x e + allowance n * δ) with h1 | h1
    · rw [h1]; norm_num
    · rw [h1]; linarith [allowance_le hz n]
  · have hu : (1 + 2 * ((H*paid w E:ℕ):ℚ) * allowance n)*δ = 1 := by
      have hq : (0:ℚ) < precision E w H := by exact_mod_cast hp
      rw [hd,show 1 + 2 * ((H*paid w E:ℕ):ℚ) * allowance n = (precision E w H:ℚ)
        by simp [precision]]
      field_simp
    unfold cost at *
    rw [Nat.cast_succ]
    linarith [price_increase hz E F w H x]

end LightEFTSpanners.SeedBudget
