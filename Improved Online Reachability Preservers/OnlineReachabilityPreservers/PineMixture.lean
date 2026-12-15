import OnlineReachabilityPreservers.PineSeparation

/-! Combine the coefficients of repeated rows to get a distribution on the original family. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem mixture (a : I → J → ℝ) (b : J → ℝ)
    (no : ¬ ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ i, ∑ j, w j*b j < ∑ j, w j*a i j) :
    ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
      ∀ j, ∑ i, μ i*a i j ≤ b j := by
  classical
  obtain ⟨x,le,hull⟩ := Set.not_disjoint_iff.mp (mt (prices a b) no)
  obtain ⟨L,_,p,y,pos,one,hit,eq⟩ := mem_convexHull_iff_exists_fintype.mp hull
  choose g hg using hit
  let μ (i) := ∑ l : L with g l = i, p l
  have sum (f : L → ℝ) : ∑ i, ∑ l with g l = i, f l = ∑ l, f l :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) f
  refine ⟨μ,fun i => sum_nonneg fun l _ => pos l,(sum p).trans one,fun j => ?_⟩
  calc
    _ = ∑ i, ∑ l with g l = i, p l*y l j := by
      refine sum_congr rfl fun i _ => ?_
      unfold μ
      rw [sum_mul]
      refine sum_congr rfl fun l hl => ?_
      rw [← hg l,(mem_filter.mp hl).2]
    _ = ∑ l, p l*y l j := sum _
    _ = x j := by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun eq j
    _ ≤ _ := le j

end
end OnlineReachabilityPreservers.Pine
