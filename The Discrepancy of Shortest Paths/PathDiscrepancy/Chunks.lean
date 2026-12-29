import PathDiscrepancy.GreedyMass
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Consecutive blocks of p projections visit every residue exactly once.
The last incomplete block has no repeated projection. -/
namespace PathDiscrepancy.Residue
open Finset
variable {p : ℕ} {f : ℕ → ℕ}

def Visits (f : ℕ → ℕ) (p : ℕ) :=
  (∀ i, f i < p) ∧ ∀ b, Set.InjOn (fun j => f (b+j)) (range p)

def tailSet (f : ℕ → ℕ) (p q r : ℕ) := (range r).image fun j => f (p*q+j)

theorem Visits.sub (hf : Visits f p) (q r : ℕ) : tailSet f p q r ⊆ range p := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (hf.1 _)

theorem Visits.permutation (hf : Visits f p) (q : ℕ) : tailSet f p q p = range p := by
  apply eq_of_subset_of_card_le (hf.sub q p)
  rw [tailSet,card_image_of_injOn (hf.2 (p*q))]

theorem Visits.last (hf : Visits f p) (q r : ℕ) (hr : r ≤ p) (z : ℕ → ℤ) :
    ∑ j ∈ range r, z (f (p*q+j)) = ∑ j ∈ tailSet f p q r, z j := by
  rw [tailSet,sum_image ((hf.2 (p*q)).mono (show (range r : Set ℕ) ⊆ range p by
    intro j hj
    exact mem_range.mpr ((mem_range.mp hj).trans_le hr)))]

theorem Visits.sum (hf : Visits f p) (q r : ℕ) (hr : r ≤ p) (z : ℕ → ℤ) :
    ∑ j ∈ range (p*q+r), z (f j) =
      (q:ℤ) * (∑ j ∈ range p, z j) + ∑ j ∈ tailSet f p q r, z j := by
  suffices eq : ∑ j ∈ range (p*q), z (f j) = (q:ℤ) * (∑ j ∈ range p, z j) by
    rw [sum_range_add,eq,hf.last q r hr z]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,ih,hf.last q p le_rfl z,hf.permutation,Nat.cast_succ]
    ring

end PathDiscrepancy.Residue
