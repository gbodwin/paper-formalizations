import OnlineReachabilityPreservers.WindowStripCertificate

/-! Sum the strict main-path loss and the auxiliary ceilings. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem totals {W d r M : ℕ} (T : (X ⊕ Y) ⊕ Z → ℕ)
    (positive : 0 < Fintype.card X)
    (main : ∀ x, 2*T (.inl (.inl x)) < W)
    (arms : ∀ y, T (.inl (.inr y)) ≤ r*(2*d))
    (ends : ∀ z, T (.inr z) ≤ r*2)
    (mass : M = Fintype.card X*W + (Fintype.card Y*(2*d) + Fintype.card Z*2))
    (cheap : 2*r*(Fintype.card Y*(2*d) + Fintype.card Z*2) ≤ Fintype.card X*W) :
    ∑ i, T i < M := by
  have : Nonempty X := Fintype.card_pos_iff.mp positive
  have a := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun x _ => main x)
  have b := sum_le_sum (s := univ) (fun y _ => arms y)
  have c := sum_le_sum (s := univ) (fun z _ => ends z)
  rw [← mul_sum] at a
  simp only [sum_const,card_univ,smul_eq_mul] at a b c
  have h : 2*(Fintype.card Y*(r*(2*d)) + Fintype.card Z*(r*2)) ≤ Fintype.card X*W :=
    le_trans (by ring_nf;exact le_rfl) cheap
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  omega

end OnlineReachabilityPreservers.WindowStrip
