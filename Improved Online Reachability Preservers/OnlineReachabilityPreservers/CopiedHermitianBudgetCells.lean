import Mathlib.FieldTheory.Cardinality
import OnlineReachabilityPreservers.FlexibleHermitianBudgetCells
import OnlineReachabilityPreservers.CopiedRegularBudgetCells

/-! Cutoff-three comparisons from several disjoint Hermitian families. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Use disjoint copies of the Hermitian construction to change the
budget step while preserving the common length and degree. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_copied_hermitian_cells
    (F : Type*) [Field F] [Fintype F] {n p length total count : ℕ}
    (countPos : 0 < count) (lengthLarge : 40 ≤ length) (totalLarge : 40 ≤ total)
    (near : count*(Fintype.card F)^5 ≤ 4*(length*total))
    (fits : let q := Fintype.card F
      (length ≤ q^2 ∧ total ≤ 2*q^3) ∨ (length ≤ q^3 ∧ total ≤ 2*q^2))
    (nFit : length*(count*(Fintype.card F)^5) ≤ n) (nCell : n < (length+1)*(count*(Fintype.card F)^5))
    (pFit : total*(count*(Fintype.card F)^5) ≤ p) (pCell : p < (total+1)*(count*(Fintype.card F)^5)) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ rows : Fin (total*(count*q^5)) → List (Fin (length*(count*q^5))), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total) ∧
        (∑ i, (rows i).length) = length*total*(count*q^5) ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  obtain ⟨rows, distinct, valid, free, _, degrees⟩ :=
    hermitian_full_three_rows_at_total_degree F (by omega : 2 ≤ length) (by omega : 3 ≤ total) fits
  exact localOrderDistinctExtremal_frozen_full_three_in_copied_regular_budget_cells
    (pow_pos Fintype.card_pos 5) countPos lengthLarge totalLarge near nFit nCell pFit pCell
    rows distinct valid free degrees

/-- Two copies of the construction over the field of order nine
certify a literal cutoff-three comparison for an entire budget cell. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_two_hermitian_nine_cells {n p : ℕ}
    (nFit : 9565938 ≤ n) (nCell : n < 9684036)
    (pFit : 43105770 ≤ p) (pCell : p < 43223868) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ rows : Fin (43105770) → List (Fin (9565938)), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = 81) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = 365) ∧
        (∑ i, (rows i).length) = 3491567370 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let _: Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 3 2
  let _ : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = 9 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 2 (by decide))
  have near : 2*(Fintype.card K)^5 ≤ 4*(81*365) := by rw [card]; decide
  have fits : 81 ≤ (Fintype.card K)^2 ∧ 365 ≤ 2*(Fintype.card K)^3 := by rw [card]; decide
  have comparison := localOrderDistinctExtremal_frozen_full_three_in_copied_hermitian_cells K
    (n := n) (p := p) (count := 2) (length := 81) (total := 365) (by decide) (by decide) (by decide)
    near (Or.inl fits) (by rw [card]; exact nFit) (by rw [card]; exact nCell)
    (by rw [card]; exact pFit) (by rw [card]; exact pCell)
  dsimp only at comparison
  rw [card] at comparison
  exact comparison

/-- The entire two-copy cell over the field of order nine is outside
the single-field Hermitian cells, in either orientation. -/
theorem two_hermitian_nine_cells_exclude_single_hermitian_cell
    (F : Type*) [Field F] [Fintype F] {n p length total : ℕ}
    (nFit : 9565938 ≤ n) (nCell : n < 9684036)
    (pFit : 43105770 ≤ p) (pCell : p < 43223868) :
    let q := Fintype.card F
    ¬ (q^5 ≤ 4*(length*total) ∧
       ((length ≤ q^2 ∧ total ≤ 2*q^3) ∨ (length ≤ q^3 ∧ total ≤ 2*q^2)) ∧
       length*q^5 ≤ n ∧ n < (length+1)*q^5 ∧ total*q^5 ≤ p ∧ p < (total+1)*q^5) := by
  let q := Fintype.card F
  change ¬ (q^5 ≤ 4*(length*total) ∧
    ((length ≤ q^2 ∧ total ≤ 2*q^3) ∨ (length ≤ q^3 ∧ total ≤ 2*q^2)) ∧
    length*q^5 ≤ n ∧ n < (length+1)*q^5 ∧ total*q^5 ≤ p ∧ p < (total+1)*q^5)
  rintro ⟨near, fits, nLower, nUpper, pLower, pUpper⟩
  have volume : q^15 ≤ 4*(n*p) := calc
    _ = q^10*q^5 := by ring
    _ ≤ q^10*(4*(length*total)) := Nat.mul_le_mul_left _ near
    _ = 4*((length*q^5)*(total*q^5)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul nLower pLower)
  have qSmall : q ≤ 10 := by
    by_contra! large
    have scaled := Nat.pow_le_pow_left large 15
    have limit : 4*(n*p) ≤ 4*(9684036*43223868) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul nCell.le pCell.le)
    exact (show ¬ 11^15 ≤ 4*(9684036*43223868) by decide) (scaled.trans (volume.trans limit))
  have notTen : q ≠ 10 := by
    intro same
    have primePower : IsPrimePow q := Fintype.isPrimePow_card_of_field
    rw [same, isPrimePow_iff_unique_prime_dvd] at primePower
    obtain ⟨_, _, unique⟩ := primePower
    have two := unique 2 ⟨by decide, by decide⟩
    have five := unique 5 ⟨by decide, by decide⟩
    exact (by decide : (2 : ℕ) ≠ 5) (two.trans five.symm)
  have qNine : q ≤ 9 := by omega
  have fifth := Nat.pow_le_pow_left qNine 5
  have square := Nat.pow_le_pow_left qNine 2
  rcases fits with ⟨width, _⟩ | ⟨_, degree⟩
  · have edge := Nat.mul_le_mul (Nat.add_le_add_right (width.trans square) 1) fifth
    exact (show ¬ 9565938 < (9^2+1)*9^5 by decide) (nFit.trans_lt (nUpper.trans_le edge))
  · have totalBound := degree.trans (Nat.mul_le_mul_left 2 square)
    have edge := Nat.mul_le_mul (Nat.add_le_add_right totalBound 1) fifth
    exact (show ¬ 43105770 < (2*9^2+1)*9^5 by decide) (pFit.trans_lt (pUpper.trans_le edge))

end OnlineReachabilityPreservers
