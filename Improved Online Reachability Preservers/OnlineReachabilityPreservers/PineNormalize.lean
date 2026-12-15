import OnlineReachabilityPreservers.PineFocus

/-! Normalize a strict separator by its least support charge. Zero cost is allowed. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Pine
open Finset
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J]
variable {U S : Finset V} {F : Finset (Finset V)} {t : J → Finset V}
variable {w : J → ℝ} {x : V → ℝ}


theorem normalize {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    {a : I → J → ℝ} {b w : J → ℝ} {D : ℝ}
    (pos : 0 < D) (cost : ∀ j, 0 ≤ b j) (pw : ∀ j, 0 ≤ w j)
    (beats : ∀ i, ∑ j, w j*b j < ∑ j, w j*(D*a i j)) :
    ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ ∑ j, u j*b j < D ∧ ∀ i, 1 ≤ ∑ j, u j*a i j := by
  let f (i) := ∑ j, w j*a i j
  obtain ⟨i,_,least⟩ := exists_min_image univ f univ_nonempty
  have win : ∑ j, w j*b j < D*f i := by
    unfold f
    rw [mul_sum]
    exact (beats i).trans_eq (sum_congr rfl fun j _ => mul_left_comm ..)
  have pf : 0 < f i := pos_of_mul_pos_right
    ((sum_nonneg (fun j _ => mul_nonneg (pw j) (cost j))).trans_lt win) pos.le
  refine ⟨fun j => w j/f i,fun j => div_nonneg (pw j) pf.le,?_,?_⟩
  · simp_rw [div_mul_eq_mul_div,← sum_div]
    exact (div_lt_iff₀ pf).mpr win
  intro k
  simp_rw [div_mul_eq_mul_div,← sum_div]
  exact (one_le_div pf).mpr (least k (mem_univ _))

end
end OnlineReachabilityPreservers.Pine
