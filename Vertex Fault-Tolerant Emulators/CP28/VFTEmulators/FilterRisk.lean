import VFTEmulators.FilterSlots
namespace VFTEmulators.FilterFan
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {D : ℕ}

def crowded (D m : ℕ) (S : Finset I) (a : I → ℕ) :=
  univ.filter fun z : Tape I D => m < 100 * amount S a z

theorem control (m : ℕ) (S : Finset I) (a : I → ℕ) (le : ∀ i, a i ≤ D) :
    D * (m * (crowded D m S a).card) ≤
      100 * ((∑ i ∈ S, a i) * Fintype.card (Tape I D)) := by
  have total : D * ∑ z : Tape I D, amount S a z =
      (∑ i ∈ S, a i) * Fintype.card (Tape I D) := by
    simp only [amount,card_filter]
    rw [sum_comm,mul_sum,sum_mul]
    exact sum_congr rfl (fun i _ => by rw [← card_filter];exact single _ _ (le i))
  have cap : m * (crowded D m S a).card ≤ 100 * ∑ z : Tape I D, amount S a z := by
    rw [mul_comm m,← smul_eq_mul,← sum_const,mul_sum]
    exact (sum_le_sum (fun z hz => (mem_filter.mp hz).2.le)).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [← total,mul_left_comm 100 D]
  exact Nat.mul_le_mul_left _ cap

def hazards (D m : ℕ) (S B : Finset I) (P : Finset (I × I)) (a : I → ℕ) :=
  crowded D m S a ∪ B.biUnion (event D a) ∪
    P.biUnion fun ij => event D a ij.1 ∩ event D a ij.2

theorem risk (m : ℕ) (S B : Finset I) (P : Finset (I × I)) (a : I → ℕ)
    (le : ∀ i, a i ≤ D) (sep : ∀ p ∈ P, p.1 ≠ p.2) :
    D^2 * m * (hazards D m S B P a).card ≤
      (100*D*(∑ i ∈ S, a i) + m*D*(∑ i ∈ B, a i) +
        m*(∑ p ∈ P, a p.1*a p.2)) * Fintype.card (Tape I D) := by
  let N := Fintype.card (Tape I D)
  have bound : (hazards D m S B P a).card ≤
      (crowded D m S a).card + (∑ i ∈ B, (event D a i).card) +
      ∑ p ∈ P, (event D a p.1 ∩ event D a p.2).card :=
    (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)) card_biUnion_le)
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [mul_add,mul_add,add_mul,add_mul]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_left D (control m S a le)).trans_eq ?_) <;> ring
    rw [show D^2*m=m*D*D by ring,mul_assoc,mul_sum]
    simp_rw [single a _ (le _)]
    rw [← sum_mul];apply le_of_eq;ring
  rw [mul_comm (D^2),mul_assoc,mul_sum]
  have pair := sum_congr (s₁ := P) (s₂ := P) rfl
    (fun i h => both a i.1 i.2 (sep i h) (le _) (le _))
  rw [pair,← sum_mul];apply le_of_eq;ring

theorem scaled {s C : ℕ} (S B : Finset I) (P : Finset (I × I)) (a : I → ℕ)
    (hs : 0 < s) (le : ∀ i, a i ≤ s^84) (sep : ∀ p ∈ P, p.1 ≠ p.2)
    (all : ∑ i ∈ S, a i ≤ C*s^122)
    (one : ∑ i ∈ B, a i ≤ C*s^82)
    (two : ∑ p ∈ P, a p.1*a p.2 ≤ C*s^167) :
    s * (hazards (s^84) (s^40) S B P a).card ≤ 102*C*Fintype.card (Tape I (s^84)) := by
  apply le_of_mul_le_mul_left _ (show 0 < s^207 by positivity)
  rw [← mul_assoc,show s^207*s = (s^84)^2*s^40 by ring]
  apply (risk (s^40) S B P a le sep).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ all)
    (Nat.mul_le_mul_left _ one)) (Nat.mul_le_mul_left _ two)).trans
  have h : C*s^206 ≤ C*s^207 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by decide))
  calc
    _ = 101*(C*s^206) + C*s^207 := by ring
    _ ≤ 101*(C*s^207) + C*s^207 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ = _ := by ring
end
end VFTEmulators.FilterFan
