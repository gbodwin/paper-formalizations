import PathDiscrepancy.GreedyMass

/-! Pair residues j and j+h for j<h, leaving residue 2h positive. -/
namespace PathDiscrepancy.Residue
open Finset

def shade (h : ℕ) (c : ℕ → Bool) (j : ℕ) : Bool :=
  if j < h then c j else if j < 2*h then !c (j-h) else true

def imbalance (h : ℕ) (S : Finset ℕ) (j : ℕ) := incidence S j - incidence S (h+j)

theorem small (h : ℕ) (S : Finset ℕ) (j : ℕ) : (imbalance h S j)^2 ≤ 1 := by
  unfold imbalance incidence
  split_ifs <;> decide

theorem decompose (h : ℕ) (c : ℕ → Bool) (S : Finset ℕ) (sub : S ⊆ range (2*h+1)) :
    ∑ j ∈ S, sign (shade h c j) =
      incidence S (2*h) + ∑ j ∈ range h, imbalance h S j * sign (c j) := by
  have eq := linearAnswer_eq (range (2*h+1)) S (shade h c)
  rw [inter_eq_right.mpr sub] at eq
  rw [← eq]
  rw [linearAnswer,sum_range_succ,show 2*h = h+h from two_mul _,sum_range_add]
  have one : sign (shade h c (h+h)) = 1 := by simp [shade,sign,show ¬h+h < 2*h by omega]
  rw [one,mul_one,add_comm _ (incidence S (h+h)),← sum_add_distrib]
  apply congrArg
  apply sum_congr rfl
  intro j hj
  have m := mem_range.mp hj
  simp [shade,m,show h+j < 2*h by omega,imbalance,add_mul,sub_eq_add_neg]

theorem period (h : ℕ) (c : ℕ → Bool) :
    ∑ j ∈ range (2*h+1), sign (shade h c j) = 1 := by
  rw [decompose h c _ Subset.rfl]
  have z : ∑ j ∈ range h, imbalance h (range (2*h+1)) j * sign (c j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have m := mem_range.mp hj
    simp [imbalance,incidence,show j < 2*h+1 by omega,show h+j < 2*h+1 by omega]
  simp [z,incidence]

end PathDiscrepancy.Residue
