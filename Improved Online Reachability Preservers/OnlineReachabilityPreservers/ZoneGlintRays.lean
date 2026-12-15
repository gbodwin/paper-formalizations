import OnlineReachabilityPreservers.ZoneGlintCeiling

/-! All positive box dimensions and the finite field estimates meet the same ceilings on two rays. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
theorem first (hx : 0 ≤ x) : Above (3*x) (2*x) (3*x) := by
  have m : 2*x ≤ 3*x := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · unfold Cedar.lower Cedar.floorLog
    rw [max_eq_left m,min_eq_right m]
    exact max_le le_rfl (max_le (by linarith) (max_le (by linarith)
      (min_le_of_left_le (by linarith))))
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_left_le (by linarith)
  intro h _
  rcases hx.eq_or_lt with rfl|pos
  · simp [Box.gain]
  have peak : Box.Peak (3*x) (2*x) 1 := by
    refine ⟨by decide,?_,?_⟩ <;> norm_num <;> linarith
  apply le_trans (add_le_add_right (peak.best (by linarith) h) _)
  rw [Box.gain_eq]
  norm_num
  linarith

theorem second (hx : 0 ≤ x) : Above (3*x) (4*x) (21/5*x) := by
  have m : 3*x ≤ 4*x := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · unfold Cedar.lower Cedar.floorLog
    rw [max_eq_right m,min_eq_left m]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith)
      (min_le_of_left_le (by linarith))))
  · exact min_le_of_right_le (by linarith)
  · exact min_le_of_right_le (by linarith)
  intro h _
  rcases hx.eq_or_lt with rfl|pos
  · simp [Box.gain]
  have peak : Box.Peak (3*x) (4*x) 4 := by
    refine ⟨by decide,?_,?_⟩ <;> norm_num <;> linarith
  apply le_trans (add_le_add_right (peak.best (by linarith) h) _)
  rw [Box.gain_eq]
  norm_num
  linarith

end
end OnlineReachabilityPreservers.FourFrontier
