import OnlineReachabilityPreservers.QuadraticBudgetCells
import OnlineReachabilityPreservers.PartialRowOrientations

/-! Fill quadratic row budgets with a chosen number of reversed groups. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Select a prescribed number of complete groups for reversal in the
restricted quadratic family. Both orientations have the same group
size. Each selected group adds one incidence to every point. -/
theorem quadratic_full_three_rows_with_reversed_groups
    (F : Type*) [Field F] [Fintype F]
    {layers slopes N P length degree extras : ℕ}
    (twoLayers : 2 ≤ layers) (twoSlopes : 2 ≤ slopes)
    (fitLayers : layers ≤ Fintype.card F) (fitSlopes : slopes ≤ (Fintype.card F)^2)
    (shape : let q := Fintype.card F
      (N = layers*q^3 ∧ P = slopes*q^3 ∧ length = layers ∧ degree = slopes) ∨
      (N = slopes*q^3 ∧ P = layers*q^3 ∧ length = slopes ∧ degree = layers))
    (fits : extras ≤ degree) :
    ∃ rows : Fin (P+extras*(Fintype.card F)^3) → List (Fin N), Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧ BridgeFree (Before rows) 3 ∧
      (∑ i, (rows i).length) = (P+extras*(Fintype.card F)^3)*length ∧
      ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree+extras := by
  obtain ⟨rows, group, _, valid, _, _, degrees, _, pair, triangle, groupCount, groupHit⟩ :=
    quadratic_full_three_rows_on_slopes_and_layers_with_groups
      F twoLayers twoSlopes fitLayers fitSlopes shape
  have long : 2 ≤ length :=
    shape.elim (fun h => h.2.2.1.symm ▸ twoLayers) (fun h => h.2.2.1.symm ▸ twoSlopes)
  exact full_three_rows_add_reversed_groups rows group (fun i => (valid i).1)
    long (fun i => (valid i).2) degrees pair triangle groupCount groupHit fits

/-- Partial reversal yields every regular degree through twice the
underlying field bound in either orientation. The row count uses
the chosen total degree multiplied by the group size. -/
theorem quadratic_full_three_rows_at_total_degree (F : Type*) [Field F] [Fintype F]
    {length total : ℕ} (lengthLarge : 2 ≤ length) (totalLarge : 3 ≤ total)
    (fits : let q := Fintype.card F
      (length ≤ q ∧ total ≤ 2*q^2) ∨ (length ≤ q^2 ∧ total ≤ 2*q)) :
    let q := Fintype.card F
    ∃ rows : Fin (total*q^3) → List (Fin (length*q^3)), Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧ BridgeFree (Before rows) 3 ∧
      (∑ i, (rows i).length) = length*total*q^3 ∧
      ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total := by
  let q := Fintype.card F
  let degree := (total+1)/2
  let extras := total-degree
  have degreeLarge : 2 ≤ degree := by dsimp [degree]; omega
  have extrasFit : extras ≤ degree := by dsimp [extras, degree]; omega
  have degreeEq : degree+extras = total := by dsimp [extras]; omega
  have rowsEq : degree*q^3 + extras*q^3 = total*q^3 := by rw [← Nat.add_mul, degreeEq]
  have seed :
      ∃ rows : Fin (degree*q^3+extras*q^3) → List (Fin (length*q^3)), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (degree*q^3+extras*q^3)*length ∧
        ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree+extras := by
    rcases fits with ⟨width, maximum⟩ | ⟨width, maximum⟩
    · change total ≤ 2*q^2 at maximum
      have degreeFit : degree ≤ q^2 := by dsimp [degree]; omega
      exact quadratic_full_three_rows_with_reversed_groups F lengthLarge degreeLarge
        width degreeFit (Or.inl ⟨rfl,rfl,rfl,rfl⟩) extrasFit
    · change total ≤ 2*q at maximum
      have degreeFit : degree ≤ q := by dsimp [degree]; omega
      exact quadratic_full_three_rows_with_reversed_groups F degreeLarge lengthLarge
        degreeFit width (Or.inr ⟨rfl,rfl,rfl,rfl⟩) extrasFit
  rw [rowsEq, degreeEq] at seed
  obtain ⟨rows, distinct, valid, free, mass, degrees⟩ := seed
  exact ⟨rows, distinct, valid, free, mass.trans (by ring), degrees⟩

/-- In the quadratic cells, use as many reversed groups as needed
to attain the requested regular degree. This removes the even-count
restriction from using both directions of every row. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_flexible_quadratic_cells
    (F : Type*) [Field F] [Fintype F] {n p length total : ℕ}
    (lengthLarge : 40 ≤ length) (totalLarge : 40 ≤ total)
    (near : (Fintype.card F)^3 ≤ 4*(length*total))
    (fits : let q := Fintype.card F
      (length ≤ q ∧ total ≤ 2*q^2) ∨ (length ≤ q^2 ∧ total ≤ 2*q))
    (nFit : length*(Fintype.card F)^3 ≤ n) (nCell : n < (length+1)*(Fintype.card F)^3)
    (pFit : total*(Fintype.card F)^3 ≤ p) (pCell : p < (total+1)*(Fintype.card F)^3) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ rows : Fin (total*q^3) → List (Fin (length*q^3)), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total) ∧
        (∑ i, (rows i).length) = length*total*q^3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let q := Fintype.card F
  let W := length*total*q^3
  change length*q^3 ≤ n at nFit
  change n < (length+1)*q^3 at nCell
  change total*q^3 ≤ p at pFit
  change p < (total+1)*q^3 at pCell
  have qPos : 0 < q := Fintype.card_pos
  have nBase : q^3 ≤ length*q^3 := by
    simpa using Nat.mul_le_mul_right (q^3) (show 1 ≤ length by omega)
  have pBase : q^3 ≤ total*q^3 := by
    simpa using Nat.mul_le_mul_right (q^3) (show 1 ≤ total by omega)
  have hn : 0 < n := (show 0 < q^3 by positivity).trans_le (nBase.trans nFit)
  have hp : 0 < p := (show 0 < q^3 by positivity).trans_le (pBase.trans pFit)
  rw [Nat.add_mul, one_mul] at nCell pCell
  obtain ⟨rows, distinct, valid, free, mass, degrees⟩ :=
    quadratic_full_three_rows_at_total_degree F (by omega : 2 ≤ length) (by omega : 3 ≤ total) fits
  have balance : (length*q^3)*total = W ∧ (total*q^3)*length = W := by constructor <;> dsimp [W] <;> ring
  have upperBound (other : Fin p → List (Fin n)) (otherSimple : ∀ i, (other i).Nodup)
      (half : HalfBridgeFree (Before other) 3) : (∑ i, (other i).length) ≤ 4*W :=
    half_three_mass_le_four_in_quadratic_cells_of_product qPos lengthLarge totalLarge near
      (Or.inl ⟨rfl,rfl⟩) nFit nCell pFit pCell other otherSimple half le_rfl
  have spare : p-total*q^3 ≤ n := by omega
  have nNear : n ≤ 2*(length*q^3) := by omega
  have pNear : p ≤ 2*(total*q^3) := by omega
  obtain ⟨paths, unique, simple, half, maximal, lower, upper, caps⟩ :=
    literal_half_maximum_frozen_full_three_of_smaller_regular_rows rows valid free degrees (by omega)
      hn hp nFit pFit spare nNear pNear balance upperBound
  exact ⟨paths, unique, simple, half, maximal, rows, distinct, valid, free, degrees, mass,
    mass.trans_le lower, by rw [mass]; exact upper, caps⟩

end OnlineReachabilityPreservers
