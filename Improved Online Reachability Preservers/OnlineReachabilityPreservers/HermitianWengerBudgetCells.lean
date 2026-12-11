import Mathlib.FieldTheory.Cardinality
import OnlineReachabilityPreservers.FlexibleHermitianBudgetCells
import OnlineReachabilityPreservers.FlexibleWengerBudgetCells
import OnlineReachabilityPreservers.CombinedRegularBudgetCells

/-! A cutoff-three budget cell combining Hermitian and Wenger families. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The Hermitian family over the field of order nine and the Wenger
family over the field of order 241 have a compatible exact length and
degree. Their disjoint union certifies this integer budget cell. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_hermitian_wenger_cells {n p : ℕ}
    (nFit : 9487530 ≤ n) (nCell : n < 9604660)
    (pFit : 42401060 ≤ p) (pCell : p < 42518190) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ rows : Fin (42401060) → List (Fin (9487530)), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = 81) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = 362) ∧
        (∑ i, (rows i).length) = 3434485860 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  let K := GaloisField 3 2
  let _ : Fintype K := Fintype.ofFinite K
  have cardK : Fintype.card K = 9 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 2 (by decide))
  have cardW : Fintype.card (ZMod 241) = 241 := ZMod.card _
  have fitsK : 81 ≤ (Fintype.card K)^2 ∧ 362 ≤ 2*(Fintype.card K)^3 := by rw [cardK]; decide
  have lengthW : 81 ≤ Fintype.card (ZMod 241) := by rw [cardW]; decide
  have totalW : 362 ≤ 2*Fintype.card (ZMod 241) := by rw [cardW]; decide
  have hermitian := hermitian_full_three_rows_at_total_degree K (length := 81) (total := 362)
    (by decide) (by decide) (Or.inl fitsK)
  have wenger := wenger_full_three_rows_at_total_degree (ZMod 241) (length := 81) (total := 362)
    (by decide) (by decide) lengthW totalW
  dsimp only at hermitian wenger
  rw [cardK] at hermitian
  rw [cardW] at wenger
  obtain ⟨left, distinctL, validL, freeL, _, degreesL⟩ := hermitian
  obtain ⟨right, distinctR, validR, freeR, _, degreesR⟩ := wenger
  exact localOrderDistinctExtremal_frozen_full_three_in_combined_regular_budget_cells
    (n := n) (p := p) (leftStep := 9^5) (rightStep := 241^2) (by decide)
    (by decide) (by decide) (by decide) nFit nCell pFit pCell
    left right distinctL distinctR validL validR freeL freeR degreesL degreesR

/-- No positive number of disjoint copies of a single Hermitian family
can place these budgets in its regular comparison cells. -/
theorem hermitian_wenger_cells_exclude_copied_hermitian_cell
    (F : Type*) [Field F] [Fintype F] {n p length total count : ℕ}
    (nFit : 9487530 ≤ n) (nCell : n < 9604660)
    (pFit : 42401060 ≤ p) (pCell : p < 42518190) (countPos : 0 < count) :
    let q := Fintype.card F
    let step := count*q^5
    ¬ (step ≤ 4*(length*total) ∧
       ((length ≤ q^2 ∧ total ≤ 2*q^3) ∨ (length ≤ q^3 ∧ total ≤ 2*q^2)) ∧
       length*step ≤ n ∧ n < (length+1)*step ∧ total*step ≤ p ∧ p < (total+1)*step) := by
  let q := Fintype.card F
  let step := count*q^5
  change ¬ (step ≤ 4*(length*total) ∧
    ((length ≤ q^2 ∧ total ≤ 2*q^3) ∨ (length ≤ q^3 ∧ total ≤ 2*q^2)) ∧
    length*step ≤ n ∧ n < (length+1)*step ∧ total*step ≤ p ∧ p < (total+1)*step)
  rintro ⟨near, fits, nLower, nUpper, pLower, pUpper⟩
  have volume : step^3 ≤ 4*(n*p) := calc
    _ = step^2*step := by ring
    _ ≤ step^2*(4*(length*total)) := Nat.mul_le_mul_left _ near
    _ = 4*((length*step)*(total*step)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul nLower pLower)
  have bound : step < 118098 := by
    by_contra! large
    have scaled := Nat.pow_le_pow_left large 3
    have limit : 4*(n*p) ≤ 4*(9604660*42518190) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul nCell.le pCell.le)
    exact (show ¬ 118098^3 ≤ 4*(9604660*42518190) by decide) (scaled.trans (volume.trans limit))
  have base : q^5 ≤ step := by simpa using Nat.mul_le_mul_right (q^5) (show 1 ≤ count by omega)
  have small : q ≤ 10 := by
    by_contra! large
    exact (show ¬ 11^5 < 118098 by decide) ((Nat.pow_le_pow_left large 5).trans_lt (base.trans_lt bound))
  have notTen : q ≠ 10 := by
    intro same
    have primePower : IsPrimePow q := Fintype.isPrimePow_card_of_field
    rw [same, isPrimePow_iff_unique_prime_dvd] at primePower
    obtain ⟨_, _, unique⟩ := primePower
    have two := unique 2 ⟨by decide, by decide⟩
    have five := unique 5 ⟨by decide, by decide⟩
    exact (by decide : (2 : ℕ) ≠ 5) (two.trans five.symm)
  have qNine : q ≤ 9 := by omega
  have square := Nat.pow_le_pow_left qNine 2
  rcases fits with ⟨width, _⟩ | ⟨_, degree⟩
  · by_cases qSmall : q ≤ 8
    · have edge := Nat.mul_le_mul
        (Nat.add_le_add_right (width.trans (Nat.pow_le_pow_left qSmall 2)) 1) bound.le
      exact (show ¬ 9487530 < (8^2+1)*118098 by decide) (nFit.trans_lt (nUpper.trans_le edge))
    · have qEq : q = 9 := by omega
      have stepEq : step = count*59049 := by dsimp only [step]; rw [qEq]; rfl
      have one : count = 1 := by omega
      have stepBound : step ≤ 59049 := by rw [stepEq, one, one_mul]
      have edge := Nat.mul_le_mul (Nat.add_le_add_right (width.trans square) 1) stepBound
      exact (show ¬ 9487530 < (9^2+1)*59049 by decide) (nFit.trans_lt (nUpper.trans_le edge))
  · have totalBound := degree.trans (Nat.mul_le_mul_left 2 square)
    have edge := Nat.mul_le_mul (Nat.add_le_add_right totalBound 1) bound.le
    exact (show ¬ 42401060 < (2*9^2+1)*118098 by decide) (pFit.trans_lt (pUpper.trans_le edge))

end OnlineReachabilityPreservers
