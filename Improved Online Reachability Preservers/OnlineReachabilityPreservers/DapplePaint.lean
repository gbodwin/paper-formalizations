import OnlineReachabilityPreservers.TangleResample

/-! Thin path labels by a common color to dilute the weight of
certificates requiring two different labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Tangle Raffle
variable {I T : Type*} [Fintype T] [Fintype I] [DecidableEq I] {D : ℕ} [NeZero D]
  (j l : T → I) (w : T → ℕ)

def penalty (g : I → Fin D) :=
  ∑ t, if g (j t) = g (l t) then w t else 0

theorem fair (diff : ∀ t, j t ≠ l t) :
    D * (∑ g : I → Fin D, penalty j l w g) = Fintype.card (I → Fin D) * ∑ t, w t := by
  have ok : Balanced (q := fun _ : Unit => D) (fun _ => id) (fun _ => 1) := by
    intro i b
    have h : (univ.filter fun x : Fin D => x = b) = {b} := by ext; simp
    exact (congrArg Finset.card h).trans (card_singleton b)
  unfold penalty
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simpa only [id_eq,sum_const,card_univ,smul_eq_mul] using
    leaf ok () (diff t) (fun _ => w t) (by intros; rfl)

theorem choose (diff : ∀ t, j t ≠ l t) :
    ∃ g : I → Fin D, D * penalty j l w g ≤ ∑ t, w t := by
  obtain ⟨g,_,low⟩ := exists_min_image univ (penalty (D := D) j l w) univ_nonempty
  have h := sum_le_sum (s := univ) fun a m => low a m
  rw [sum_const,card_univ,smul_eq_mul] at h
  refine ⟨g,Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := I → Fin D))⟩
  rw [mul_left_comm,← fair j l w diff]
  exact Nat.mul_le_mul_left _ h

def cells (g : I → Fin D) (b : Fin D) :=
  univ.filter fun t => g (j t) = b ∧ g (l t) = b

omit [DecidableEq I] [Fintype I] [NeZero D] in
theorem prices (g : I → Fin D) :
    (∑ b, ∑ t ∈ cells j l g b, w t) = penalty j l w g := by
  unfold cells penalty
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (g (j t))]
  · simp [eq_comm]
  · intro b _ h
    simp [Ne.symm h]
  simp

end OnlineReachabilityPreservers.Dapple
