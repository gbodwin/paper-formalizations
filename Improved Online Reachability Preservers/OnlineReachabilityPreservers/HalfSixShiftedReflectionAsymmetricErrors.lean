import OnlineReachabilityPreservers.HalfSixShiftedReflectionExceptionDebit

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical

/-- Bounds on the two directed endpoint errors can be independent. -/
theorem shifted_crossing_only_implies_asymmetric_boundary_error {L a b c d head tail : ℕ}
    (positive : 0 < L) (ordered : a ≤ b) (cross : a / L ≠ b / L)
    (same : c / L = d / L) (leftError : c ≤ a + tail) (rightError : b ≤ d + head) :
    L - a % L ≤ tail ∨ b % L < head := by
  have quotient : a / L < b / L := (Nat.div_le_div_right ordered).lt_of_ne cross
  let cut := L * (a / L + 1)
  have cutLe : cut ≤ L * (b / L) := Nat.mul_le_mul_left L (Nat.succ_le_of_lt quotient)
  have divisionA := Nat.mod_add_div a L
  have divisionB := Nat.mod_add_div b L
  by_cases past : cut ≤ c
  · left
    unfold cut at past
    rw [Nat.mul_add, Nat.mul_one] at past
    omega
  · have beforeD : d < cut := by
      by_contra! reaches
      have after : a / L + 1 ≤ d / L := (Nat.le_div_iff_mul_le positive).mpr (by
        simpa only [cut, Nat.mul_comm] using reaches)
      have ahead : a / L + 1 ≤ c / L := same ▸ after
      have start := Nat.mul_le_mul_left L ahead
      have divisionC := Nat.mod_add_div c L
      exact past (show cut ≤ c by omega)
    right
    omega

/-- A reflected comparison can use the tail allowance on its first
source endpoint and the head allowance on its last. -/
theorem shifted_crossing_only_implies_reflected_asymmetric_boundary_error
    {L a b c d h head tail : ℕ} (positive : 0 < L) (ordered : a ≤ b) (reverse : c ≤ d)
    (aligned : h % L = L - 1)
    (cross : a / L ≠ b / L) (survives : c / L = d / L)
    (leftError : h ≤ a + d + tail) (rightError : b + c ≤ h + head) :
    L - a % L ≤ tail ∨ b % L < head := by
  let padding := L * (d + 1)
  let H := h + padding
  have roomy : d ≤ H := by
    have big := Nat.mul_le_mul_right (d + 1) positive
    dsimp only [H, padding]
    omega
  have shiftedRank : (a + padding) / L ≠ (b + padding) / L := by
    dsimp only [padding]
    rw [Nat.add_mul_div_left _ _ positive, Nat.add_mul_div_left _ _ positive]
    omega
  have modulus : H % L = L - 1 := by
    simpa only [H, padding, Nat.add_mul_mod_self_left] using aligned
  have reflect : (H - d) / L = (H - c) / L := by
    have first : H - d + d = H := Nat.sub_add_cancel roomy
    have second : H - c + c = H := Nat.sub_add_cancel (reverse.trans roomy)
    exact (shiftedQuotients_eq_iff_of_reflected_ranks positive (first.trans second.symm)
      (by simpa only [first] using modulus)).mpr survives
  have bound := shifted_crossing_only_implies_asymmetric_boundary_error positive
    (Nat.add_le_add_right ordered padding) shiftedRank reflect
    (show H - d ≤ a + padding + tail by dsimp only [H]; omega)
    (show b + padding ≤ H - c + head by dsimp only [H] at *; omega)
  simpa only [padding, Nat.add_mul_mod_self_left] using bound

/-- Choose the last aligned boundary below the tail-expanded start.
It is feasible exactly when it also meets the head-expanded end. -/
theorem exists_aligned_reflectionRank_with_independent_errors_iff
    {L start finish head tail : ℕ} (positive : 0 < L) :
    (∃ h : ℕ, h % L = L - 1 ∧ h ≤ start + tail ∧ finish ≤ h + head) ↔
    let q := (start + tail + 1) / L
    0 < q ∧ finish ≤ L * q - 1 + head := by
  have bound : (∃ h : ℕ, h % L = L - 1 ∧ h ≤ start + tail ∧ finish ≤ h + head) ↔
      ∃ h : ℕ, h % L = L - 1 ∧ h ≤ (start + tail) + 0 ∧ finish - head ≤ h + 0 := by
    constructor
    · rintro ⟨h, aligned, left, right⟩
      exact ⟨h, aligned, by omega, by omega⟩
    · rintro ⟨h, aligned, left, right⟩
      exact ⟨h, aligned, by omega, by omega⟩
  rw [bound, exists_aligned_reflectionRank_iff positive]
  dsimp only
  simp only [Nat.add_zero]
  omega

private theorem shifted_wrap_block_eq_asymmetric {L a b o : ℕ} (positive : 0 < L) :
    (a + o % L) / L = (b + o % L) / L ↔ (a + o) / L = (b + o) / L := by
  have unwrap (x : ℕ) : x + o = x + o % L + L * (o / L) := by
    have split := Nat.mod_add_div o L
    omega
  rw [unwrap a, unwrap b, Nat.add_mul_div_left _ _ positive, Nat.add_mul_div_left _ _ positive]
  omega

/-- With opposite signs, the two signed moves sum to a full block,
so the reflected asymmetric error persists through all phases. -/
theorem signed_crossing_only_implies_reflected_asymmetric_boundary_error {r L a b c d h head tail : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (s : Fin L) (i j : Fin r)
    (different : sign i ≠ sign j) (ordered : a ≤ b) (reverse : c ≤ d)
    (aligned : h % L = L - 1)
    (leftError : h ≤ a + (origin i).val + (d + (origin j).val) + tail)
    (rightError : b + (origin i).val + (c + (origin j).val) ≤ h + head)
    (cross : let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (a + (phase i).val) / L ≠ (b + (phase i).val) / L)
    (survives : let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (c + (phase j).val) / L = (d + (phase j).val) / L) :
    let phase := shiftedSignedCommonHalfSixPhase origin sign s
    L - (a + (phase i).val) % L ≤ tail ∨ (b + (phase i).val) % L < head := by
  let move k := if sign k then s.val else L - s.val
  let o k := (origin k).val + move k
  have positive := Nat.zero_lt_of_lt s.isLt
  have total : move i + move j = L := by
    have fit := s.isLt
    cases hi : sign i <;> cases hj : sign j <;> simp [hi, hj, move] at different ⊢
  have addUnwrapped : ∀ k x, (x + (shiftedSignedCommonHalfSixPhase origin sign s k).val) % L =
      (x + o k) % L := fun k x => Nat.add_mod_mod x (o k) L
  have cross' : (a + o i) / L ≠ (b + o i) / L :=
    (not_congr (shifted_wrap_block_eq_asymmetric positive)).mp cross
  have survives' : (c + o j) / L = (d + o j) / L :=
    (shifted_wrap_block_eq_asymmetric positive).mp survives
  have left : h + L ≤ a + o i + (d + o j) + tail := by dsimp only [o]; omega
  have right : b + o i + (c + o j) ≤ h + L + head := by dsimp only [o]; omega
  dsimp only
  rw [addUnwrapped, addUnwrapped]
  exact shifted_crossing_only_implies_reflected_asymmetric_boundary_error positive
    (Nat.add_le_add_right ordered _) (Nat.add_le_add_right reverse _)
    (by rw [Nat.add_mod_right, aligned]) cross' survives' left right


/-- An opposite-sign case is eligible if one aligned boundary meets
both source allowances. The quotient selects the last candidate. -/
def halfSixOppositeCaseFitsAsymmetricReflection {n r L : ℕ} (rows : Fin r → List (Fin n))
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (head tail : Fin r → ℕ)
    (pair : Fin r × Fin r × Fin n × Fin n) : Prop :=
  let ⟨i, j, x, y⟩ := pair
  let start := (rows i).idxOf x + (origin i).val + ((rows j).idxOf x + (origin j).val)
  let finish := (rows i).idxOf y + (origin i).val + ((rows j).idxOf y + (origin j).val)
  let q := (start + tail i + 1) / L
  sign i ≠ sign j ∧ 0 < q ∧ finish ≤ L * q - 1 + head i

theorem halfSixOppositeCaseFitsAsymmetricReflection_eq_twoSided {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (T : Fin r → ℕ) (pair : Fin r × Fin r × Fin n × Fin n) :
    halfSixOppositeCaseFitsAsymmetricReflection rows origin sign T T pair =
      halfSixOppositeCaseFitsBand rows origin sign (T pair.1) pair := by
  rcases pair with ⟨i,j,x,y⟩
  rfl

end OnlineReachabilityPreservers
