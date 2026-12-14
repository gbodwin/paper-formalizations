import OnlineReachabilityPreservers.DappleRestriction
import OnlineReachabilityPreservers.HingeCleaning

/-! One path coloring controls two families of charges. Each charge
comes with two distinct paths that have to survive together. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Orbit
open Finset Dapple
variable {I T S : Type*} [Fintype I] [DecidableEq I] [Fintype T] [Fintype S]
  {D N B : ℕ} [NeZero D] (j l : T → I) (i r : S → I) (w : T → ℕ) (u : S → ℕ)

theorem pick (v : I → ℕ) (hn : 0 < N) (hb : 0 < B)
    (diff : ∀ t, j t ≠ l t) (other : ∀ s, i s ≠ r s)
    (first : 800*(∑ t, w t) ≤ D*N*∑ a, v a)
    (second : 800*(∑ s, u s) ≤ D*B*∑ a, v a) :
    ∃ (g : I → Fin D) (b : Fin D),
      (∑ a, v a) ≤ 2*D*gain v g b ∧
      200*(∑ t ∈ cells j l g b, w t) ≤ N*gain v g b ∧
      200*(∑ s ∈ cells i r g b, u s) ≤ B*gain v g b := by
  let M := ∑ a, v a
  by_contra bad
  have each (g : I → Fin D) (b : Fin D) :
      2*D*N*B*gain v g b < N*B*M +
        400*D*B*(∑ t ∈ cells j l g b, w t) + 400*D*N*(∑ s ∈ cells i r g b, u s) := by
    have hd := NeZero.pos D
    by_contra! h
    apply bad
    refine ⟨g,b,?_,?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn hb)
      unfold M at h
      exact ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)).trans_eq (by ring)
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D*B by positivity)
      rw [show 2*D*B*(N*gain v g b) = 2*D*N*B*gain v g b by ring, ← mul_assoc, show 2*D*B*200 = 400*D*B by ring]
      exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans h)
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D*N by positivity)
      rw [show 2*D*N*(B*gain v g b) = 2*D*N*B*gain v g b by ring, ← mul_assoc, show 2*D*N*200 = 400*D*N by ring]
      exact (Nat.le_add_left _ _).trans h
  have all (g : I → Fin D) := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin D))
    (fun b _ => each g b)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum,prices,gains] at all
  have total := sum_lt_sum_of_nonempty (univ_nonempty (α := I → Fin D)) (fun g _ => all g)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    ← mul_sum,← mul_sum] at total
  unfold M at total
  nlinarith only [total,
    congrArg (800*B * ·) (fair (D := D) j l w diff),
    congrArg (800*N * ·) (fair (D := D) i r u other),
    Nat.mul_le_mul_left (B*Fintype.card (I → Fin D)) first,
    Nat.mul_le_mul_left (N*Fintype.card (I → Fin D)) second]

end OnlineReachabilityPreservers.Orbit
