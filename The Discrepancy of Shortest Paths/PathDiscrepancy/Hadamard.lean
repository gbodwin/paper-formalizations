import PathDiscrepancy.Spectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The normalized Hadamard calculation in §8 and Appendix A.
Take the +1 columns on each path. Normalizing column zero allows the
all-ones part of the matrix to be absorbed into that coordinate. -/
namespace PathDiscrepancy.Hadamard
open Finset
def entry (H : ℕ → ℕ → Bool) (i j : ℕ) := sign (H i j)
def block (n : ℕ) (H : ℕ → ℕ → Bool) (i : ℕ) := (range n).filter (fun j => H i j = true)

structure Normal (n : ℕ) (H : ℕ → ℕ → Bool) : Prop where
  pos : 0 < n
  first : ∀ i < n, H i 0 = true
  orth : ∀ j < n, ∀ k < n, (∑ i ∈ range n, entry H i j * entry H i k) =
    if j = k then (n:ℤ) else 0

variable {n : ℕ} {H : ℕ → ℕ → Bool}

theorem Normal.norm (h : Normal n H) (v : ℕ → ℤ) :
    (∑ i ∈ range n, (∑ j ∈ range n, entry H i j * v j)^2) =
      (n:ℤ) * ∑ j ∈ range n, (v j)^2 := by
  have expand : ∀ i, (∑ j ∈ range n, entry H i j * v j)^2 =
      ∑ j ∈ range n, ∑ k ∈ range n, entry H i j * entry H i k * (v j * v k) := by
    intro i
    rw [sq,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp_rw [expand]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  have contract : ∀ k ∈ range n, (∑ i ∈ range n, entry H i j * entry H i k * (v j * v k)) =
      if j = k then (n:ℤ)*v j^2 else 0 := by
    intro k hk
    rw [← sum_mul,h.orth j (mem_range.mp hj) k (mem_range.mp hk)]
    split
    · next eq => subst k; ring
    · simp
  rw [sum_congr rfl contract]
  simp [hj]

def shifted (n : ℕ) (c : ℕ → Bool) (j : ℕ) :=
  sign (c j) + if j = 0 then ∑ k ∈ range n, sign (c k) else 0

theorem Normal.row (h : Normal n H) (c : ℕ → Bool) (i : ℕ) (hi : i < n) :
    (∑ j ∈ range n, entry H i j * shifted n c j) =
      2 * linearAnswer (range n) (block n H i) c := by
  simp only [shifted,mul_add,sum_add_distrib,mul_ite,mul_zero]
  rw [sum_ite_eq' _ 0]
  simp only [mem_range,h.pos,↓reduceIte,entry,h.first i hi,show sign true = 1 by rfl,one_mul]
  rw [← sum_add_distrib,linearAnswer,mul_sum]
  apply sum_congr rfl
  intro j hj
  cases e : H i j <;> cases c j <;> simp [incidence,block,hj,e,sign]

theorem norm_lower (n : ℕ) (c : ℕ → Bool) :
    (n:ℤ)-1 ≤ ∑ j ∈ range n, (shifted n c j)^2 := by
  calc
    _ ≤ (((range n).erase 0).card:ℤ) := by
      have card := card_le_card (show range n ⊆ insert 0 ((range n).erase 0) by
        intro j hj
        by_cases e : j = 0 <;> simp [e,hj])
      have := card_insert_le 0 ((range n).erase 0)
      rw [card_range] at card
      omega
    _ = ∑ _ ∈ (range n).erase 0, (1:ℤ) := by simp
    _ ≤ ∑ j ∈ (range n).erase 0, (shifted n c j)^2 := by
      refine sum_le_sum fun j hj => ?_
      have ne := (mem_erase.mp hj).1
      cases e : c j <;> simp [shifted,ne,e,sign]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem Normal.mass (h : Normal n H) (c : ℕ → Bool) :
    n*(n-1) ≤ 4*RMS.squares (range n) (block n H) (range n) c := by
  have b := mul_le_mul_of_nonneg_left (norm_lower n c) (Int.natCast_nonneg n)
  rw [← h.norm] at b
  have a : (n:ℤ)*((n:ℤ)-1) ≤ 4 * (RMS.squares (range n) (block n H) (range n) c:ℤ) := by
    apply b.trans
    rw [RMS.squares,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [h.row c i (mem_range.mp hi),Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    exact le_of_eq (by ring)
  have := h.pos
  rw [show (n:ℤ)-1 = ((n-1:ℕ):ℤ) by omega] at a
  exact_mod_cast a

end PathDiscrepancy.Hadamard
