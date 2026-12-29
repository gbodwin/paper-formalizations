import PathDiscrepancy.Changes

namespace PathDiscrepancy.Entropy
open Finset Packing
variable {X : Type*} [DecidableEq X] {H s : ℕ} {D : Finset X} {c : X → Bool}

theorem chain (small : s ≤ H) (N F : ℕ → Finset (Finset X)) (last : N (H+1) = ∅)
    (edge : ∀ j ≤ H, ∀ x ∈ N j, ∃ y ∈ insert ∅ (N (j+1)),
      x \ y ∈ F j ∧ y \ x ∈ F j)
    (test : ∀ j ≤ H, ∀ S ∈ F j, 2^H * (linearAnswer D S c).natAbs ≤ 4^s * weight H s j) :
    ∀ x ∈ insert ∅ (N 0), (linearAnswer D x c).natAbs ≤ 6*4^s := by
  let cost := fun j => 2 * (4^s * (∑ i ∈ range j, weight H s i))
  have step (j : ℕ) (le : j ≤ H+1) : ∀ x ∈ insert ∅ (N j),
      2^H * (linearAnswer D x c).natAbs + cost j ≤ cost (H+1) := by
    induction le using Nat.decreasingInduction with
    | self =>
      intro x hx
      simp [last] at hx
      simp [hx,linearAnswer_eq]
    | of_succ j le ih =>
      intro x hx
      have e : cost (j+1) = cost j + 2 * (4^s * weight H s j) := by
        simp only [cost,sum_range_succ,mul_add]
      rcases mem_insert.mp hx with e0|m
      · subst x
        have b := ih ∅ (mem_insert_self _ _)
        simp only [linearAnswer_eq,inter_empty,sum_empty,Int.natAbs_zero,mul_zero,zero_add] at b ⊢
        omega
      have lj : j ≤ H := by omega
      obtain ⟨y,hy,l,r⟩ := edge j lj _ m
      have a := ih y hy
      have t := Nat.mul_le_mul_left (2^H) (triangle D x y c)
      rw [mul_add,mul_add] at t
      have b := test j lj _ l
      have d := test j lj _ r
      omega
  intro x hx
  have b := step 0 (Nat.zero_le _) _ hx
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos H)
  calc
    _ ≤ cost (H+1) := (Nat.le_add_right _ _).trans b
    _ ≤ 2 * (4^s * (3*2^H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (budget small))
    _ = _ := by ring

theorem near_zero {x y : Finset X} (close : Close x y (4*16^0))
    (b : (linearAnswer D y c).natAbs ≤ 6*4^s) : (linearAnswer D x c).natAbs ≤ 14*4^s := by
  have h := triangle D x y c
  have l := (unit D _ c).trans close.1
  have r := (unit D _ c).trans close.2
  have pos : 0 < 4^s := Nat.pow_pos (by decide)
  omega

end PathDiscrepancy.Entropy
