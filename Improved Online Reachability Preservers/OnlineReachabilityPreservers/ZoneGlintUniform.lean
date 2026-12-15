import OnlineReachabilityPreservers.ZoneGlintBound

/-! The exact larger-budget exponent certified by these estimates with a constant slack. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
def Uniform (b : ℝ) : Prop :=
  ∃ A : ℝ, ∀ n p : ℕ, 0 < n → 0 < p → (∃ rows : Family n p, LiteralHalf 4 rows) →
    ∀ z, Above (log n) (log p) z →
      Cedar.upper (log n) (log p) ≤ b * max (log n) (log p) + z + A

theorem uniform : Uniform b ↔ 3983/40000 ≤ b := by
  constructor
  · rintro ⟨A,H⟩
    have e : 3983/10000 ≤ b*4 := by
      apply coefficient (A:=A)
      intro t ht
      have pos : 0 < t := by omega
      have nonneg := log_nonneg (by exact_mod_cast pos : (1:ℝ) ≤ t)
      have f := H (t^3) (t^4) (by positivity) (by positivity) (feasible ht le_rfl)
      simp only [Nat.cast_pow,log_pow] at f
      norm_num at f
      have m := f _ (second nonneg)
      unfold Cedar.upper at m
      rw [max_eq_right (show 3*log t ≤ 4*log t by linarith),max_le_iff,max_le_iff] at m
      linarith only [m.2.2]
    linarith
  intro lo
  refine ⟨0,?_⟩
  intro n p hn hp _ z t
  have hx := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have hy := log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)
  rw [add_zero]
  apply (combined hx hy t).trans
  apply add_le_add_left
  apply min_le_of_right_le
  have h := mul_le_mul_of_nonneg_right lo (hx.trans (le_max_left (log n) (log p)))
  have l := le_max_left (log n) (log p)
  have r := le_max_right (log n) (log p)
  apply max_le <;> linarith

theorem diagonal : Pays b b ↔ 3983/70000 ≤ b := by
  constructor
  · intro r
    linarith only [(necessary r).2]
  intro h
  have pos : 0 ≤ b := by linarith
  apply (sharp pos pos).2
  constructor <;> linarith

end
end OnlineReachabilityPreservers.FourFrontier
