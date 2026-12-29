import Spanning.Tail
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

namespace Spanning.Screen
open Finset
variable {A : Type} [Fintype A] {L : ℕ}

def poll (vote : A → Bool) (x : Fin L → A) : Bool :=
  decide (L ≤ 2*(univ.filter fun i => vote (x i) = true).card)

omit [Fintype A] in
theorem poll_wrong {vote : A → Bool} {x : Fin L → A} {b : Bool}
    (e : poll vote x ≠ b) :
    L ≤ 2*(univ.filter fun i => vote (x i) ≠ b).card := by
  cases b
  · simpa [poll] using e
  · have h := card_filter_add_card_filter_not (s := univ) (fun i => vote (x i) = true)
    rw [card_univ,Fintype.card_fin] at h
    simp [poll] at e
    change L ≤ 2*(univ.filter fun i => ¬ vote (x i) = true).card
    omega

theorem amplification (vote : A → Bool) (b : Bool) (L : ℕ)
    (err : 16*(univ.filter fun a => vote a ≠ b).card ≤ Fintype.card A) :
    2^L*(univ.filter fun x : Fin L → A => poll vote x ≠ b).card ≤
      Fintype.card (Fin L → A) := by
  let W (a : A) := if vote a ≠ b then 16 else (1:ℕ)
  have one : ∑ a, W a ≤ 2*Fintype.card A := by
    have h : ∑ a, W a = ∑ a : A, (1 + if vote a ≠ b then 15 else (0:ℕ)) :=
      sum_congr rfl fun a _ => by unfold W;split <;> rfl
    rw [h,sum_add_distrib,← sum_filter]
    simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
    omega
  let E := univ.filter fun x : Fin L → A => poll vote x ≠ b
  have bad (x : Fin L → A) (h : x ∈ E) : 4^L ≤ ∏ i, W (x i) := by
    unfold W
    rw [← prod_filter,prod_const,show (16:ℕ) = 4^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (poll_wrong (mem_filter.mp h).2)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^L by exact Nat.two_pow_pos _)
  calc
    _ = ∑ _ ∈ E, 4^L := by
      rw [← mul_assoc,← mul_pow,show (2:ℕ)*2 = 4 by rfl,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ ≤ ∑ x ∈ E, ∏ i, W (x i) := sum_le_sum bad
    _ ≤ ∑ x : Fin L → A, ∏ i, W (x i) := sum_le_sum_of_subset (filter_subset _ _)
    _ = (∑ a, W a)^L := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin L => A) (fun _ a => W a)]
      simp
    _ ≤ (2*Fintype.card A)^L := Nat.pow_le_pow_left one _
    _ = _ := by simp [mul_pow]

end Spanning.Screen
