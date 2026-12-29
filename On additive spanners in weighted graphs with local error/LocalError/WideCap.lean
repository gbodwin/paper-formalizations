import LocalError.TapeAll

/-! The corrected §3.3 caps are four times the clipped means, with
one floor after multiplication. The older mean caps are unchanged. -/
namespace LocalError.Raised
open Bernoulli Finset
variable {V : Type} [Fintype V] [DecidableEq V] {t k : ℕ}

def cap (n t k : ℕ) := 4*n*min k t/t

def space (V : Type) [Fintype V] [DecidableEq V] (t k : ℕ) :=
  accepts V (cut t k) (cap (Fintype.card V) t k)

/-- At least three quarters of raw labelings survive. -/
theorem accepts_three (k : ℕ) (ht : 0 < t) (hn : 0 < Fintype.card V) :
    3*Fintype.card (V → Fin t) ≤ 4*(space V t k).card := by
  let n := Fintype.card V
  let B := cut t k
  let m := cap n t k
  let D := (univ : Finset (V → Fin t)).filter (fun f => ¬(roots B f).card ≤ m)
  have hs : D.card * (m+1) ≤ ∑ f : V → Fin t, (roots B f).card := by
    have h := sum_le_sum (s := D) (fun f hf => Nat.succ_le_of_lt (not_le.mp (mem_filter.mp hf).2))
    simpa using h.trans (sum_le_sum_of_subset (subset_univ _))
  have he : (space V t k).card + D.card = t^n := by
    unfold space accepts D m n B
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fun,Fintype.card_fin]
  have h1 : t*(m+1)*D.card ≤ n*B.card*t^n := by
    rw [show t*(m+1)*D.card = D.card*(m+1)*t by ring]
    exact (Nat.mul_le_mul_right t hs).trans (mean B hn).le
  have h2 : 4*(n*B.card) < t*(m+1) := by
    unfold m B cap
    rw [cut_card,← mul_assoc]
    exact Nat.lt_mul_div_succ _ ht
  have h3 : 4*D.card ≤ t^n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t*(m+1) by positivity)
    calc
      _ = 4*(t*(m+1)*D.card) := by ring
      _ ≤ 4*(n*B.card*t^n) := Nat.mul_le_mul_left _ h1
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h2.le
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold n at *
  omega

theorem space_live (k : ℕ) (ht : 0 < t) (hn : 0 < Fintype.card V) :
    (space V t k).Nonempty := by
  have h := accepts_three k ht hn
  rw [Fintype.card_fun,Fintype.card_fin] at h
  have := Nat.pow_pos (n := Fintype.card V) ht
  exact card_pos.mp (by omega)

omit [Fintype V] [DecidableEq V] in
private theorem clipped_half (A : Finset V) (ht : 0 < t) (h : t ≤ 2*(A.card*k)) :
    t ≤ 2*(A.card*(cut t k).card) := by
  rw [cut_card]
  rcases le_total k t with hk|hk
  · rwa [min_eq_left hk]
  rw [min_eq_right hk]
  have hp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (ht.trans_le h))
  have := Nat.le_mul_of_pos_left t hp
  omega

/-- With one hit protected, every further target of expected size
at least one half is hit with conditional probability at least 1/5. -/
theorem hit_step {S : Finset (V → Fin t)} {i : ℕ}
    (h : Protected S (cut t k) (cap (Fintype.card V) t k) i) (hi : i ≤ 1)
    (A : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V) (ha : t ≤ 2*(A.card*k)) :
    S.card ≤ 5*(hits S (cut t k) A).card := by
  have hA := clipped_half A ht ha
  let m := cap (Fintype.card V) t k
  have hm : 2 ≤ m := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    have hu := hA.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (card_le_univ A)))
    rw [cut_card] at hu
    exact (Nat.mul_le_mul_left 2 hu).trans (le_of_eq (by ring))
  have hb : 0 < (cut t k).card :=
    Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (ht.trans_le hA))
  apply h.rate A 2 2 ht hn hA
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*(cut t k).card by positivity)
  have hs : 4*Fintype.card V*(cut t k).card ≤ t*(m+1) := by
    rw [cut_card]
    exact (Nat.lt_mul_div_succ _ ht).le
  calc
    _ = 4*Fintype.card V*(cut t k).card := by ring
    _ ≤ t*(m+1) := hs
    _ ≤ 2*(A.card*(cut t k).card)*(4*(m-i)) := Nat.mul_le_mul hA (by omega)
    _ = 2*(A.card*(m-i))*(4*(cut t k).card) := by ring

theorem joint_hit (A C : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V)
    (ha : t ≤ 2*(A.card*k)) (hc : t ≤ 2*(C.card*k)) :
    let S := space V t k
    S.card ≤ 25*(hits (hits S (cut t k) A) (cut t k) C).card := by
  let m := cap (Fintype.card V) t k
  have h1 := hit_step (firstProtected V (cut t k) m) (by decide) A ht hn ha
  have h2 := hit_step (secondProtected (cut t k) m A) le_rfl C ht hn hc
  unfold space
  dsimp only
  unfold m at *
  omega

end LocalError.Raised
