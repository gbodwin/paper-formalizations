import OnlineReachabilityPreservers.RegularBudgetCells
import OnlineReachabilityPreservers.WengerThreeRows
import OnlineReachabilityPreservers.PartialRowOrientations

/-! Fill Wenger row budgets with a chosen number of reversed groups. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Add the reversals of all rows in a prescribed number of Wenger
groups. Both orientations have the same group size. Each selected
group adds one incidence to every vertex. -/
theorem wenger_full_three_rows_with_reversed_groups
    (F : Type*) [Field F] [Fintype F]
    {layers slopes N P length degree extras : ℕ}
    (twoLayers : 2 ≤ layers) (twoSlopes : 2 ≤ slopes)
    (fitLayers : layers ≤ Fintype.card F) (fitSlopes : slopes ≤ Fintype.card F)
    (shape : let q := Fintype.card F
      (N = layers*q^2 ∧ P = slopes*q^2 ∧ length = layers ∧ degree = slopes) ∨
      (N = slopes*q^2 ∧ P = layers*q^2 ∧ length = slopes ∧ degree = layers))
    (fits : extras ≤ degree) :
    ∃ rows : Fin (P+extras*(Fintype.card F)^2) → List (Fin N), Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧ BridgeFree (Before rows) 3 ∧
      (∑ i, (rows i).length) = (P+extras*(Fintype.card F)^2)*length ∧
      ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree+extras := by
  obtain ⟨rows, group, _, valid, _, _, degrees, _, pair, triangle, groupCount, groupHit⟩ :=
    wenger_full_three_rows_on_slopes_and_layers_with_groups
      F twoLayers twoSlopes fitLayers fitSlopes shape
  have long : 2 ≤ length :=
    shape.elim (fun h => h.2.2.1.symm ▸ twoLayers) (fun h => h.2.2.1.symm ▸ twoSlopes)
  exact full_three_rows_add_reversed_groups rows group (fun i => (valid i).1)
    long (fun i => (valid i).2) degrees pair triangle groupCount groupHit fits

/-- Partial reversal yields every regular degree through twice the
underlying field bound in either orientation. The row count uses
the chosen total degree multiplied by the group size. -/
theorem wenger_full_three_rows_at_total_degree (F : Type*) [Field F] [Fintype F]
    {length total : ℕ} (lengthLarge : 2 ≤ length) (totalLarge : 3 ≤ total)
    (lengthFit : length ≤ Fintype.card F) (totalFit : total ≤ 2*Fintype.card F) :
    let q := Fintype.card F
    ∃ rows : Fin (total*q^2) → List (Fin (length*q^2)), Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧ BridgeFree (Before rows) 3 ∧
      (∑ i, (rows i).length) = length*total*q^2 ∧
      ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total := by
  let q := Fintype.card F
  let degree := (total+1)/2
  let extras := total-degree
  have degreeLarge : 2 ≤ degree := by dsimp [degree]; omega
  have extrasFit : extras ≤ degree := by dsimp [extras, degree]; omega
  have degreeEq : degree+extras = total := by dsimp [extras]; omega
  have rowsEq : degree*q^2 + extras*q^2 = total*q^2 := by rw [← Nat.add_mul, degreeEq]
  have degreeFit : degree ≤ q := by dsimp [degree]; omega
  have seed := wenger_full_three_rows_with_reversed_groups F lengthLarge degreeLarge
    lengthFit degreeFit (Or.inl ⟨rfl,rfl,rfl,rfl⟩) extrasFit
  rw [rowsEq, degreeEq] at seed
  obtain ⟨rows, distinct, valid, free, mass, degrees⟩ := seed
  exact ⟨rows, distinct, valid, free, mass.trans (by ring), degrees⟩

/-- In the Wenger cells, use as many reversed groups as needed
to attain the requested regular degree. This removes the even-count
restriction from using both directions of every row. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_flexible_wenger_cells
    (F : Type*) [Field F] [Fintype F] {n p length total : ℕ}
    (lengthLarge : 40 ≤ length) (totalLarge : 40 ≤ total)
    (near : (Fintype.card F)^2 ≤ 4*(length*total))
    (lengthFit : length ≤ Fintype.card F) (totalFit : total ≤ 2*Fintype.card F)
    (nFit : length*(Fintype.card F)^2 ≤ n) (nCell : n < (length+1)*(Fintype.card F)^2)
    (pFit : total*(Fintype.card F)^2 ≤ p) (pCell : p < (total+1)*(Fintype.card F)^2) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ rows : Fin (total*q^2) → List (Fin (length*q^2)), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total) ∧
        (∑ i, (rows i).length) = length*total*q^2 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  obtain ⟨rows, distinct, valid, free, _, degrees⟩ :=
    wenger_full_three_rows_at_total_degree F (by omega : 2 ≤ length) (by omega : 3 ≤ total)
      lengthFit totalFit
  exact localOrderDistinctExtremal_frozen_full_three_in_regular_budget_cells
    (pow_pos Fintype.card_pos 2) lengthLarge totalLarge near nFit nCell pFit pCell
    rows distinct valid free degrees

end OnlineReachabilityPreservers
