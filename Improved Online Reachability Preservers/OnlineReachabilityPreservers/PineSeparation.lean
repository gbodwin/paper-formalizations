import OnlineReachabilityPreservers.MapleFrozen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! A finite alternative with one simultaneous bound on every coordinate. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem prices (a : I → J → ℝ) (b : J → ℝ)
    (no : Disjoint (Set.Iic b) (convexHull ℝ (Set.range a))) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ i, ∑ j, w j*b j < ∑ j, w j*a i j := by
  classical
  obtain ⟨f,u,v,low,gap,high⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic _) isClosed_Iic (convex_convexHull ..)
    ((Set.finite_range a).isCompact_convexHull ℝ) no
  let e (j : J) : J → ℝ := Pi.single j 1
  have repr (x : J → ℝ) : ∑ j, f (e j)*x j = f x := by
    have h : ∑ j, x j • e j = x := by
      ext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg f h
  refine ⟨fun j => f (e j),?_,fun i => ?_⟩
  · intro j
    by_contra! neg
    have bound := low b (Set.mem_Iic.mpr le_rfl)
    let c := (f b-u)/f (e j)
    have pos : 0 ≤ c := div_nonneg_of_nonpos (sub_nonpos.mpr bound.le) neg.le
    have le : b-c • e j ≤ b := by
      apply sub_le_self
      intro k
      simp [e,Pi.single_apply]
      split <;> simp [pos]
    have small := low _ (Set.mem_Iic.mpr le)
    rw [map_sub,map_smul,smul_eq_mul,show c*f (e j) = f b-u from div_mul_cancel₀ _ neg.ne] at small
    linarith
  · rw [repr,repr]
    exact ((low b (Set.mem_Iic.mpr le_rfl)).trans gap).trans
      (high _ (subset_convexHull ℝ _ (Set.mem_range_self i)))

end
end OnlineReachabilityPreservers.Pine
