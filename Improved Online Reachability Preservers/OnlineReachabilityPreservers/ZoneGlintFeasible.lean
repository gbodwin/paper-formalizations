import OnlineReachabilityPreservers.ZoneGlintRays

/-! The two extreme rays use feasible distinct path counts even before cleaning. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
variable {t : ℕ}

theorem feasible (ht : 2 ≤ t) (le : p ≤ t^4) :
    ∃ rows : Family (t^3) p, LiteralHalf 4 rows := by
  have room : p ≤ (t^3)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      _ ≤ t^4 * 2^2 := Nat.mul_le_mul_right _ le
      _ ≤ t^4 * t^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ = (t^3)^2 := by ring
  obtain ⟨rows,d,v,free⟩ := (literal_full_all_feasible_iff (n:=t^3) (p:=p)).mpr (by omega)
  have ok : BridgeFree (Before rows) 4 := fun j _ => free j
  exact ⟨rows,d,v,ok.halfFree⟩

theorem coefficient {c d A : ℝ}
    (est : ∀ t : ℕ, 2 ≤ t → c*log t ≤ d*log t + A) : c ≤ d := by
  by_contra! gt
  obtain ⟨t, H⟩ := exists_nat_gt (exp (A/(c-d)) + 2)
  have pos := exp_pos (A/(c-d))
  have ht : 2 ≤ t := by exact_mod_cast (show (2:ℝ) ≤ t by linarith)
  have hi := (lt_log_iff_exp_lt (by linarith : 0 < (t:ℝ))).mpr
    (show exp (A/(c-d)) < (t:ℝ) by linarith)
  rw [div_lt_iff₀ (by linarith : 0 < c-d)] at hi
  linarith only [est t ht, hi]

end
end OnlineReachabilityPreservers.FourFrontier
