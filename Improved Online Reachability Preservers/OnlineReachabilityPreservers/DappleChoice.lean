import OnlineReachabilityPreservers.DapplePaint

/-! Choose a color with enough capacity after all collision charges. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset
variable {I T : Type*} [Fintype T] [Fintype I] [DecidableEq I] {D : ℕ} [NeZero D]
  (j l : T → I) (w : T → ℕ)

def gain (v : I → ℕ) (g : I → Fin D) (b : Fin D) :=
  ∑ i, if g i = b then v i else 0

omit [DecidableEq I] [NeZero D] in
theorem gains (v : I → ℕ) (g : I → Fin D) : ∑ b, gain v g b = ∑ i, v i := by
  unfold gain
  rw [sum_comm]
  simp

theorem pick {M N : ℕ} (v : I → ℕ) (diff : ∀ t, j t ≠ l t)
    (mass : M ≤ 2 * ∑ i, v i) (afford : 20 * (∑ t, w t) ≤ D*N*M) :
    ∃ (g : I → Fin D) (b : Fin D),
      4*N*M + 10*D*(∑ t ∈ cells j l g b, w t) ≤ 9*D*N*gain v g b := by
  obtain ⟨g,h⟩ := Dapple.choose (D := D) j l w diff
  by_contra! bad
  have s := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin D)) (fun b _ => bad g b)
  rw [sum_add_distrib,sum_const,← mul_sum,← mul_sum,gains,prices,card_univ,
    smul_eq_mul,Fintype.card_fin] at s
  nlinarith only [s,Nat.mul_le_mul_left (D*N) mass,h,afford]

end OnlineReachabilityPreservers.Dapple
