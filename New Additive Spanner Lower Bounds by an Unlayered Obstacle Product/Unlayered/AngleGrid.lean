import Unlayered.BaseCounts
namespace Unlayered.Grid
open Annulus
variable {w h r : ℕ} {W : Finset Vec}

/-- Original angular hypotheses and signed convexity supply all base-grid assumptions. -/
theorem of_angle {ψ : ℝ} (hr : 0 < r) (hw : 4*r ≤ w) (hc : ψ ≤ Real.pi/4)
    (ht : Real.tan ψ ≤ (h : ℝ)/(2*w))
    (hv : ∀ v ∈ W, (r : ℤ) ≤ 2*v.1 ∧ v.1 ≤ r ∧ 0 ≤ angle v ∧ angle v ≤ ψ)
    (hs : Base.Strong W) : Conditions w h r W := by
  refine ⟨by exact_mod_cast hw,?_,hs⟩
  intro v h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hv v h
  exact ⟨h₁,h₂,angular_shape (by omega : 0 < w) (by omega) h₃ h₄ hc ht⟩

end Unlayered.Grid
