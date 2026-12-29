import SharpBalance
namespace DynamicSpanners.Sharp

theorem length_le {l : ℕ} (big : 128 ≤ l) : l ≤ L l := by
  have := (slack big).1
  omega

theorem dominates {C l : ℕ} (big : 128 ≤ l) (c : C ≤ L l) :
    (16*C)^24 * L l^16 * l^24 < order l := by
  have a := Nat.mul_le_mul (Nat.mul_le_mul_right (L l ^ 16)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 c) 24)) (Nat.pow_le_pow_left (length_le big) 24)
  apply a.trans_lt
  rw [Nat.mul_pow,show (16:ℕ) = 2^4 by decide,← Nat.pow_mul]
  unfold L order
  rw [← Nat.pow_mul 2 l,← Nat.pow_mul 2 l,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have h := (slack big).2
  omega

theorem exceeds {C l s z : ℕ} (big : 128 ≤ l) (c : C ≤ L l)
    (width : s^8 ≤ order l ^ 5) (load : order l ^ 2 ≤ 16*s*z) :
    C^3 * order l^4 * L l^2 * l^3 < z^3 := by
  by_contra! small
  have upper : order l ^ 48 ≤ (16*C)^24 * L l^16 * l^24 * order l^47 := by
    calc
      _ = (order l^2)^24 := by rw [← Nat.pow_mul]
      _ ≤ (16*s*z)^24 := Nat.pow_le_pow_left load _
      _ = 16^24 * (s^8)^3 * (z^3)^8 := by
        rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
      _ ≤ 16^24 * (order l^5)^3 * (C^3 * order l^4 * L l^2 * l^3)^8 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _))
          (Nat.pow_le_pow_left small _)
      _ = _ := by ring
  have a : 0 < order l := Nat.pow_pos (by decide)
  exact Nat.not_lt_of_ge upper (by
    rw [show order l ^ 48 = order l * order l ^ 47 from Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (dominates big c) (Nat.pow_pos a))

theorem logarithms {l C : ℕ} (big : 128 ≤ l) (c : C ≤ L l) :
    512 * C * L l^2 < order l := by
  have h := (slack big).2
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 512 c)).trans_lt
  rw [show (512:ℕ)=2^9 by decide]
  unfold L order
  rw [← Nat.pow_mul 2 l,← Nat.pow_add,← Nat.pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  omega

theorem even_order {l : ℕ} (big : 128 ≤ l) : order l = 8*2^(L l-3) := by
  have := (slack big).1
  rw [show (8:ℕ)=2^3 by decide,← Nat.pow_add,show 3+(L l-3) = L l by omega]
  rfl

theorem width_small {l s : ℕ} (big : 128 ≤ l) (width : s^8 ≤ order l ^ 5) :
    2*s ≤ order l := by
  have p : 2^3 ≤ order l := Nat.pow_le_pow_right (by decide) (by have := (slack big).1; omega)
  have t : 2^8 ≤ order l ^ 3 := (by decide : (2:ℕ)^8 ≤ (2^3)^3).trans (Nat.pow_le_pow_left p 3)
  by_contra! h
  have bad := Nat.pow_lt_pow_left h (by decide : 8 ≠ 0)
  rw [Nat.mul_pow] at bad
  have a := Nat.mul_le_mul t width
  rw [← Nat.pow_add] at a
  exact Nat.not_lt_of_ge a bad

theorem count {m s : ℕ} (hs : 0 < s) (sm : s ≤ m) :
    m ≤ ((m+s-1)/s)*s ∧ ((m+s-1)/s)*s ≤ 2*m := by
  have a := Nat.lt_mul_div_succ (m+s-1) hs
  rw [Nat.mul_succ,Nat.mul_comm s] at a
  have b := Nat.div_mul_le_self (m+s-1) s
  omega
end DynamicSpanners.Sharp
