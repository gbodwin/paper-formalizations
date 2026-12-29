import Spanning.ScreenVote

namespace Spanning.Screen
open Finset

theorem first_hit (f s m : ℕ) : (f+s)^(m+1) ≤ f^m*(f+s)+m*s*(f+s)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have u := Nat.mul_le_mul_right (f+s) ih
    have v := Nat.mul_le_mul_right (s*(f+s))
      (Nat.pow_le_pow_left (Nat.le_add_right f s) m)
    simp only [pow_succ] at u ⊢
    linarith only [u,v]

variable {A : Type} [Fintype A] [DecidableEq A] {d L : ℕ}
def trial (S : Finset A) (w : Fin (d*4) → A) : Bool := decide (∃ i, w i ∈ S)
def screen (S : Finset A) (x : Fin L → Fin (d*4) → A) : Bool := poll (trial S) x

theorem misses_eq (S : Finset A) (d : ℕ) :
    (univ.filter fun w : Fin (d*4) → A => trial S w ≠ true) = misses univ S (d*4) := by
  ext
  simp [trial,misses,tapes]

theorem frequent (S : Finset A) (pd : 0 < d) (big : Fintype.card A ≤ d*S.card) (L : ℕ) :
    2^L*(univ.filter fun x : Fin L → Fin (d*4) → A => screen S x ≠ true).card ≤
      Fintype.card (Fin L → Fin (d*4) → A) := by
  apply amplification (trial S) true
  rw [misses_eq]
  have h := uniform_miss_bound (subset_univ S) pd ((card_le_univ _).trans big) 4
  rw [tapes_card,card_univ] at h
  simpa using h

theorem infrequent (S : Finset A) (pos : 0 < Fintype.card A)
    (small : 16*(d*4)*S.card ≤ Fintype.card A) (L : ℕ) :
    2^L*(univ.filter fun x : Fin L → Fin (d*4) → A => screen S x ≠ false).card ≤
      Fintype.card (Fin L → Fin (d*4) → A) := by
  apply amplification (trial S) false
  have a := card_filter_add_card_filter_not (s := univ)
    (fun w : Fin (d*4) → A => trial S w = true)
  rw [misses_eq,Spanning.count_misses,card_univ] at a
  let m := d*4
  let f := (univ \ S).card
  let t := Fintype.card A
  have e : f+S.card = t := by
    unfold f t
    rw [card_sdiff_add_card_eq_card (subset_univ S),card_univ]
  have u := first_hit f S.card m
  rw [e,pow_succ] at u
  have h : 16*(t^m) ≤ 16*(f^m)+t^m := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [u,Nat.mul_le_mul_right (t^m) (show 16*m*S.card ≤ t from small)]
  have eq : Fintype.card (Fin (d*4) → A) = t^m := by simp [t,m]
  rw [eq] at a ⊢
  simp only [Bool.not_eq_false]
  change _ + f^m = t^m at a
  omega

end Spanning.Screen
