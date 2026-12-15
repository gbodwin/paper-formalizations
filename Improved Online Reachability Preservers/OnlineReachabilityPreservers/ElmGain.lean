import OnlineReachabilityPreservers.ElmCost

/-! Evaluate the logarithmic bounds along both critical rays. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Real

theorem scale {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    price (x*s) (y*s) = price x y*s ∧ Cedar.price (x*s) (y*s) = Cedar.price x y*s := by
  simp only [price,Cedar.price,Cedar.upper,Cedar.lower,Cedar.floorLog,floorLog,
    max_mul_of_nonneg _ _ hs,min_mul_of_nonneg _ _ hs,div_eq_mul_inv,add_mul,sub_mul,
    mul_assoc,mul_comm (8:ℝ)⁻¹ s,mul_comm (6:ℝ)⁻¹ s]
  rw [← mul_assoc (min x y) s, min_mul_of_nonneg _ _ hs]
  exact ⟨rfl,rfl⟩

theorem rays {t : ℕ} (ht : 0 < t) :
    cost (t^7) (t^6) ≤ (t:ℝ)^(983/2500:ℝ) ∧
    (t:ℝ)^(1/4:ℝ)*exp (price (log (t^7:ℕ)) (log (t^6:ℕ))) =
      exp (Cedar.price (log (t^7:ℕ)) (log (t^6:ℕ))) ∧
    price (log (t^3:ℕ)) (log (t^2:ℕ)) = 1/12*log (t^3:ℕ) := by
  have pos : 0 < (t:ℝ) := by exact_mod_cast ht
  have u : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have a := scale (log_nonneg u) 7 6
  have b := scale (log_nonneg u) 3 2
  simp only [cost,Nat.cast_pow,log_pow,Nat.cast_ofNat,a.1,a.2,b.1,values.1,values.2.1]
  refine ⟨min_le_of_right_le (max_le (one_le_rpow u (by norm_num)) ?_),?_,?_⟩
  · rw [rpow_def_of_pos pos,mul_comm]
  · rw [rpow_def_of_pos pos,← exp_add]
    congr 1
    linear_combination -(log t)*values.2.2 - (log t)*values.2.1
  ring

end OnlineReachabilityPreservers.Elm
