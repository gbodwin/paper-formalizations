import OnlineReachabilityPreservers.PineMixture

/-! The retained mass minus the total cost of active subsets is affine in any one coordinate. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}
def gain (U : Finset V) (t : J → Finset V) (w : J → ℝ) (x : V → ℝ) :=
  (∑ v ∈ U, x v) - ∑ j, w j * ∏ v ∈ t j, x v

theorem line (U : Finset V) (t : J → Finset V) (w : J → ℝ) (x : V → ℝ) (v : V) :
    gain U t w x = (1-x v)*gain U t w (Function.update x v 0) +
      x v*gain U t w (Function.update x v 1) := by
  have prod (s : Finset V) : ∏ u ∈ s, x u =
      (1-x v)*(∏ u ∈ s, Function.update x v 0 u) +
        x v*(∏ u ∈ s, Function.update x v 1 u) := by
    by_cases h : v ∈ s
    · have orig := prod_update_of_mem h x (x v)
      rw [Function.update_eq_self] at orig
      rw [prod_update_of_mem h,prod_update_of_mem h,orig]
      ring
    rw [prod_update_of_notMem h,prod_update_of_notMem h]
    ring
  unfold gain
  rw [mul_sub,mul_sub,sub_add_sub_comm, mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    by_cases h : u = v
    · subst u; simp
    rw [Function.update_of_ne h,Function.update_of_ne h];ring
  refine sum_congr rfl fun j _ => ?_
  rw [prod (t j)]
  ring

end
end OnlineReachabilityPreservers.Pine
