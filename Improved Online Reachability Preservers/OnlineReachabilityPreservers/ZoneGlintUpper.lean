import OnlineReachabilityPreservers.ZoneGlintCeiling

/-! Three supporting lines control the full comparison on the entire budget quadrant. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
theorem large_vertex (hy : 0 ≤ y) (yx : y ≤ x) (t : Above x y z) :
    Cedar.upper x y ≤ bill x y + z := by
  have s := t.1
  unfold Cedar.lower Cedar.floorLog at s
  rw [max_eq_left yx,min_eq_right yx,max_le_iff,max_le_iff,max_le_iff,min_le_iff] at s
  have hx := hy.trans yx
  unfold Cedar.upper bill
  rw [← min_add_add_right,← min_add_add_right,le_min_iff,le_min_iff]
  rcases s with ⟨h,j,k,u|u⟩ <;>
    simp only [max_le_iff] <;> repeat' apply And.intro
  all_goals linarith

theorem large_path (hx : 0 ≤ x) (xy : x ≤ y) (t : Above x y z) :
    Cedar.upper x y ≤ bill x y + z := by
  have s := t.1
  unfold Cedar.lower Cedar.floorLog at s
  rw [max_eq_right xy,min_eq_left xy,max_le_iff,max_le_iff,max_le_iff,min_le_iff] at s
  have d := t.2.2.1
  rw [Hazel.floorLog,min_le_iff] at d
  have f := t.2.2.2 4 (by decide)
  rw [Box.gain_eq] at f
  norm_num at f
  have u : Cedar.upper x y ≤ max y (5983/10000*x+14017/20000*y) := by
    unfold Cedar.upper
    rw [max_eq_right xy]
    exact max_le (le_max_left ..) (max_le (le_max_of_le_right (by linarith)) (le_max_right ..))
  refine u.trans ?_
  unfold bill
  rw [← min_add_add_right,← min_add_add_right,le_min_iff,le_min_iff]
  rcases s with ⟨h,j,k,w|w⟩ <;> rcases d with d|d <;>
    simp only [max_le_iff] <;> repeat' apply And.intro
  all_goals linarith

theorem control (hx : 0 ≤ x) (hy : 0 ≤ y) (t : Above x y z) :
    Cedar.upper x y ≤ bill x y + z :=
  (le_total x y).elim (fun h => large_path hx h t) (fun h => large_vertex hy h t)

end
end OnlineReachabilityPreservers.FourFrontier
