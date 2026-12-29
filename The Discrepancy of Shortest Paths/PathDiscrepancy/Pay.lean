import PathDiscrepancy.Changes

namespace PathDiscrepancy.Entropy
open Finset Packing
variable {X : Type*} [DecidableEq X] {A : Finset X} {W H s B : ℕ}

omit [DecidableEq X] in
theorem pay (small : s ≤ H) (F : ℕ → Finset (Finset X))
    (size : ∀ j, (F j).card * 256^j ≤ 2*W^2)
    (enough : 6*B*W^2 ≤ A.card * 256^s) :
    B * (∑ j ∈ range (H+1), (F j).card * 256^j * weight H s j) ≤ A.card * 256^s * 2^H := by
  calc
    _ ≤ B * (∑ j ∈ range (H+1), 2*W^2 * weight H s j) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun j _ => Nat.mul_le_mul_right _ (size j))
    _ = B * (2*W^2 * ∑ j ∈ range (H+1), weight H s j) := by rw [← mul_sum]
    _ ≤ B * (2*W^2 * (3*2^H)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (budget small))
    _ = 6*B*W^2 * 2^H := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ enough

theorem terminal (W H : ℕ) (big : W ≤ H)
    (N : ℕ → Finset (Finset X)) (size : ∀ j, (N j).card * (16^j)^2 ≤ W^2) :
    N (H+1) = ∅ := by
  by_contra ne
  have h := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  have a : W < 16^(H+1) := big.trans_lt ((show H < 2^H from Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ H)).trans
      (Nat.pow_le_pow_left (by decide) _)))
  exact (Nat.pow_lt_pow_left a (by decide : 2 ≠ 0)).not_ge
    ((Nat.le_mul_of_pos_left _ h).trans (size _))

theorem layers {R : Finset (Finset X)} (sub : ∀ x ∈ R, x ⊆ A)
    (N : ℕ → Finset (Finset X)) (inside : ∀ j, N j ⊆ R)
    (size : ∀ j, (N j).card * (16^j)^2 ≤ W^2)
    (cover : ∀ j, ∀ x ∈ R, ∃ y ∈ insert ∅ (N j), Close x y (4*16^j)) :
    ∃ F : ℕ → Finset (Finset X), (∀ j, (F j).card * 256^j ≤ 2*W^2) ∧
      (∀ j, ∀ S ∈ F j, S ⊆ A ∧ S.card ≤ 64*16^j) ∧
      ∀ j, ∀ x ∈ N j, ∃ y ∈ insert ∅ (N (j+1)), x \ y ∈ F j ∧ y \ x ∈ F j := by
  have inc (j : ℕ) : ∀ x ∈ N j, x ⊆ A := fun _ h => sub _ (inside j h)
  choose F card data edge using fun j => differences (inc j) (inc (j+1))
    (fun _ hx => cover (j+1) _ (inside j hx))
  refine ⟨F,fun j => ?_,fun j S h => ?_,edge⟩
  · calc
      _ ≤ 2*(N j).card * 256^j := Nat.mul_le_mul_right _ (card j)
      _ = 2*((N j).card * (16^j)^2) := by
        rw [mul_assoc,← pow_mul,mul_comm j, pow_mul 16 2]
        rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (size j)
  · obtain ⟨u,v⟩ := data j S h
    rw [pow_succ] at v
    exact ⟨u,by omega⟩

end PathDiscrepancy.Entropy
