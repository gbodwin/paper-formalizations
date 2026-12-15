import OnlineReachabilityPreservers.ZoneGlintMovingPower

/-! Necessary powers even with an arbitrary constant factor at each fixed iteration. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
variable {r : ℝ}

def PaysAt (r : ℝ) (a b : ℝ) : Prop :=
  ∃ A : ℝ, ∀ n p : ℕ, 0 < n → 0 < p → (∃ rows : Family n p, LiteralHalf 4 rows) →
    ∀ z, Above (log n) (log p) z →
      online r (log n) (log p) ≤ a*log n + b*log p + z + A

theorem force (q : PaysAt r a b) : terms r a b := by
  obtain ⟨A,H⟩ := q
  constructor
  · apply coefficient (A:=A)
    intro t ht
    have pos : 0 < t := by omega
    have f := H (t^3) (t^2) (by positivity) (by positivity)
      (feasible ht (Nat.pow_le_pow_right pos (by decide)))
    simp only [Nat.cast_pow,log_pow] at f
    norm_num at f
    have m := f _ (first (log_nonneg (by exact_mod_cast pos)))
    unfold online at m
    rw [max_le_iff,max_le_iff,max_le_iff] at m
    linarith only [m.2.1]
  apply coefficient (A:=A)
  intro t ht
  have pos : 0 < t := by omega
  have f := H (t^3) (t^4) (by positivity) (by positivity) (feasible ht le_rfl)
  simp only [Nat.cast_pow,log_pow] at f
  norm_num at f
  have m := f _ (second (log_nonneg (by exact_mod_cast pos)))
  unfold online at m
  rw [max_le_iff,max_le_iff,max_le_iff] at m
  unfold boundary
  linarith only [m.2.2]


def UniformAt (r : ℝ) (b : ℝ) : Prop :=
  ∃ A : ℝ, ∀ n p : ℕ, 0 < n → 0 < p → (∃ rows : Family n p, LiteralHalf 4 rows) →
  ∀ z, Above (log n) (log p) z →
    online r (log n) (log p) ≤ b * max (log n) (log p) + z + A

theorem force_max (q : UniformAt r b) : boundary r/4 ≤ b := by
  obtain ⟨A,H⟩ := q
  have e : boundary r ≤ b*4 := by
    apply coefficient (A:=A)
    intro t ht
    have pos : 0 < t := by omega
    have nonneg := log_nonneg (by exact_mod_cast pos : (1:ℝ) ≤ t)
    have f := H (t^3) (t^4) (by positivity) (by positivity) (feasible ht le_rfl)
    simp only [Nat.cast_pow,log_pow] at f
    norm_num at f
    have m := f _ (second nonneg)
    unfold online at m
    rw [max_eq_right (show 3*log t ≤ 4*log t by linarith),max_le_iff,max_le_iff] at m
    unfold boundary
    linarith only [m.2.2]
  linarith

end
end OnlineReachabilityPreservers.FourFrontier
