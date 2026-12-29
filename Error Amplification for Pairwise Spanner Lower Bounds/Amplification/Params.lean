import Amplification.Partition
namespace Amplification
open scoped Classical
noncomputable section
open Partition

structure Sizes (m p t b c j r : ℕ) : Prop where
  pos : 0 < b
  rows : 0 < r
  jobs : 0 < j
  budget : j*r + 2*((r-1)*j) ≤ c
  enough : c ≤ t*j
  few : t*j ≤ 4*p
  forced : m ≤ 2*(c*b)
  wide : t ≤ 32*r
  narrow : r ≤ t

theorem sizes {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y)
    (t : ℕ) (ht : 0 < t) (hm : t ≤ 2 * Fintype.card X) (hp : t ≤ 2 * Fintype.card Y) :
    ∃ b j r, Sizes (Fintype.card X) (Fintype.card Y) t b (Fintype.card (Bin f b)) j r := by
  let m := Fintype.card X
  let p := Fintype.card Y
  let b := m/(2*p)+1
  let c := Fintype.card (Bin f b)
  have h₀ : 0 < b := Nat.succ_pos _
  have bound : m ≤ 2*(c*b) := by
    have loss : m ≤ c*b + p*(b-1) := bin_loss f b h₀
    have small : (b-1)*(2*p) ≤ m := Nat.div_mul_le_self m (2*p)
    nlinarith
  have hdiv : m < b*(2*p) := by
    unfold b
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add (by unfold p; omega)
  have hle : c ≤ 2*p := Nat.le_of_mul_le_mul_right
    ((bin_le f b).trans (hdiv.le.trans_eq (mul_comm _ _))) h₀
  have hc : t ≤ 6*c := by
    by_cases h : m < 2*p
    · have hb : b = 1 := by simp [b,Nat.div_eq_of_lt h]
      rw [hb,mul_one] at bound
      change t ≤ 2*m at hm
      omega
    have e : (b-1)*(2*p) ≤ m := Nat.div_mul_le_self m (2*p)
    have e' : b*p ≤ m := by
      have h' : (b-1)*(2*p) + 2*p = b*(2*p) := by rw [← Nat.succ_mul, show (b-1).succ = b by omega]
      nlinarith
    have ep : p ≤ 2*c := Nat.le_of_mul_le_mul_right (by nlinarith) h₀
    change t ≤ 2*p at hp
    omega
  let j := (c-1)/t+1
  let r := (t-1)/32+1
  have hj : 0 < j := Nat.succ_pos _
  have he : c ≤ t*j := by
    rw [mul_comm]
    unfold j
    rw [Nat.succ_mul]
    have h := Nat.lt_div_mul_add (a := c-1) ht
    omega
  have low : t*j ≤ c+t := by
    rw [mul_comm]
    unfold j
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (c-1) t
    omega
  have hjc : j ≤ c := by
    unfold j
    have := Nat.div_le_self (c-1) t
    omega
  have hr : r ≤ t := by unfold r; omega
  change t ≤ 2*p at hp
  refine ⟨b,j,r,h₀,Nat.succ_pos _,hj,?_,he,by omega,bound,by unfold r; omega,hr⟩
  change j*r + 2*((r-1)*j) ≤ c
  by_cases h : r = 1
  · simpa [h]
  have hr' : 32*(r-1) ≤ t := by unfold r; omega
  have hj' := Nat.mul_le_mul_right j hr'
  have hmul : j*r ≤ 2*((r-1)*j) :=
    (mul_comm j r).trans_le ((Nat.mul_le_mul_right j (by unfold r at *; omega : r ≤ 2*(r-1))).trans_eq
      (mul_assoc ..))
  nlinarith
end
end Amplification
