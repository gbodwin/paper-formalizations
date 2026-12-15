import OnlineReachabilityPreservers.ZoneGlintUpper
import OnlineReachabilityPreservers.ZoneGlintFeasible

/-! Sharpness applies to the inequalities used in this comparison, not to the extremal ratio. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
/-- The exponent pair pays the gap between the specified estimates, allowing
a constant additive slack in log space. Only feasible budgets are tested. -/
def Pays (a b : ℝ) : Prop :=
  ∃ A : ℝ, ∀ n p : ℕ, 0 < n → 0 < p → (∃ rows : Family n p, LiteralHalf 4 rows) →
    ∀ z, Above (log n) (log p) z →
      Cedar.upper (log n) (log p) ≤ a*log n + b*log p + z + A

theorem necessary (r : Pays a b) : Region a b := by
  obtain ⟨A,H⟩ := r
  constructor
  · apply coefficient (A:=A)
    intro t ht
    have pos : 0 < t := by omega
    have f := H (t^3) (t^2) (by positivity) (by positivity)
      (feasible ht (Nat.pow_le_pow_right pos (by decide)))
    simp only [Nat.cast_pow,log_pow] at f
    norm_num at f
    have m := f _ (first (log_nonneg (by exact_mod_cast pos)))
    unfold Cedar.upper at m
    rw [max_le_iff,max_le_iff,max_le_iff] at m
    linarith only [m.2.1]
  apply coefficient (A:=A)
  intro t ht
  have pos : 0 < t := by omega
  have f := H (t^3) (t^4) (by positivity) (by positivity) (feasible ht le_rfl)
  simp only [Nat.cast_pow,log_pow] at f
  norm_num at f
  have m := f _ (second (log_nonneg (by exact_mod_cast pos)))
  unfold Cedar.upper at m
  rw [max_le_iff,max_le_iff,max_le_iff] at m
  linarith only [m.2.2]

theorem sharp (ha : 0 ≤ a) (hb : 0 ≤ b) : Pays a b ↔ Region a b := by
  refine ⟨necessary,fun r => ⟨0,?_⟩⟩
  intro n p hn hp _ z hi
  have x0 := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have y0 := log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)
  rw [add_zero]
  exact (control x0 y0 hi).trans (add_le_add_left (pay x0 y0 ha hb r) _)

end
end OnlineReachabilityPreservers.FourFrontier
