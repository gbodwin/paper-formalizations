import Spanning.DriftPay

namespace Spanning.Out.Drift
open Finset Classical
variable {n : ℕ} {G : Graph (Vertex n)} {q : Vertex n → ℕ} {v : Vertex n}

theorem count_step (h : q v < (nb G v).card) :
    (law G q).card * ((nb G v).card - q v) =
    (q v + 1) * (law G (step q v)).card := by
  have e := transport h (fun _ => 1)
  have a : (∑ x ∈ law G q, ∑ _ ∈ fresh G x v, (1:ℕ)) =
      ∑ _ ∈ law G q, ((nb G v).card - q v) := by
    apply sum_congr rfl
    intro x hx
    simp [avail hx]
  rw [a] at e
  simpa using e

theorem saturated (h : (nb G v).card ≤ q v) :
    law G (step q v) = law G q := by
  unfold law
  congr 1
  funext i
  by_cases e : i = v
  · subst i
    simp only [step,Function.update_self,draw,min_eq_right h,min_eq_right (h.trans
      (Nat.le_succ _))]
  · rw [step,Function.update_of_ne e]

theorem step_mean (G : Graph (Vertex n)) (q b : Vertex n → ℕ) (v : Vertex n)
    :
    (law G q).card * (∑ x ∈ law G (step q v), energy G (step b v) x) ≤
    (law G (step q v)).card * (∑ x ∈ law G q, energy G b x) := by
  by_cases l : q v < (nb G v).card
  · have i : (∑ x ∈ law G q, ∑ w ∈ fresh G x v, energy G (step b v) (take x v w)) ≤
        ∑ x ∈ law G q, ((nb G v).card - q v)*energy G b x := by
      apply sum_le_sum
      intro x hx
      exact (one_draw G x b v).trans_eq (by rw [avail hx])
    rw [transport l,← mul_sum] at i
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (q v))
    have j := Nat.mul_le_mul_left (law G q).card i
    rw [← mul_assoc (law G q).card ((nb G v).card - q v),count_step l] at j
    exact (mul_left_comm ..).le.trans (j.trans_eq (mul_assoc ..))
  · rw [saturated (le_of_not_gt l)]
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro x hx
    have z := (card_le_card (remain G x v)).trans_eq (avail hx v)
    have e : (bad G (unionRows x) v).card = 0 := by omega
    simp only [energy,fee_step,e,add_zero,Nat.le_refl]

end Spanning.Out.Drift
