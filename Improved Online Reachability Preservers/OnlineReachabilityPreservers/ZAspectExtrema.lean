import OnlineReachabilityPreservers.ZAspectProfile

/-! Sharpness here concerns only the affine rates. It is not a
lower bound on the true ratio of the two extremal functions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Aspect
variable {k : ℕ} {x y : ℝ}

theorem peak (four : 4 ≤ k) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ profile k 1 t = vertex k) ∧
    (∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ profile k 1 t = path k*t) := by
  rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl|rfl|h
  · refine ⟨⟨5/6,?_⟩,⟨2/3,?_⟩⟩ <;> norm_num [profile,vertex,path,Band.slope,max_def]
  · refine ⟨⟨14/15,?_⟩,⟨14/15,?_⟩⟩ <;> norm_num [profile,vertex,path,Band.slope,max_def]
  refine ⟨⟨1,?_⟩,⟨1,?_⟩⟩ <;>
    norm_num [profile,vertex,path,Band.slope,min_eq_right h,show k ≠ 4 by omega,
      show k ≠ 5 by omega,max_def]

theorem shoulder (le : y ≤ x) :
    profile k x y ≤ max 0 ((2*y-x)/4) := by
  have a : x ≤ max x (max (2/3*x+1/2*y) (Band.slope k*x+y)) := le_max_left ..
  have b : 2/3*x+1/2*y ≤ max x (max (2/3*x+1/2*y) (Band.slope k*x+y)) :=
    (le_max_left ..).trans (le_max_right ..)
  unfold profile
  apply max_le_max_left
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

end OnlineReachabilityPreservers.Comparison.Aspect
