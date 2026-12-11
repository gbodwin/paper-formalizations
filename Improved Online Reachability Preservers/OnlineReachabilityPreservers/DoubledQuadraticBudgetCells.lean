import OnlineReachabilityPreservers.OppositeOrientationFullThree
import OnlineReachabilityPreservers.QuadraticBudgetCells

/-! Allow both directions of each row in a restricted quadratic family. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Independently restricted quadratic layers and slopes can use both
directions of every row. The vertex budget and width stay fixed, while
the row budget, vertex degree, and mass double. -/
theorem quadratic_full_three_rows_in_both_orientations
    (F : Type*) [Field F] [Fintype F]
    {layers slopes N P length degree : ℕ}
    (twoLayers : 2 ≤ layers) (twoSlopes : 2 ≤ slopes)
    (fitLayers : layers ≤ Fintype.card F) (fitSlopes : slopes ≤ (Fintype.card F)^2)
    (shape : let q := Fintype.card F
      (N = layers*q^3 ∧ P = slopes*q^3 ∧ length = layers ∧ degree = slopes) ∨
      (N = slopes*q^3 ∧ P = layers*q^3 ∧ length = slopes ∧ degree = layers)) :
    ∃ rows : Fin (2*P) → List (Fin N), Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧ BridgeFree (Before rows) 3 ∧
      (∑ i, (rows i).length) = 2*P*length ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = 2*degree) ∧
      listOutputAverageCaps rows := by
  obtain ⟨rows, _, valid, _, _, degrees, _, pair, triangle⟩ :=
    quadratic_full_three_rows_on_slopes_and_layers_with_incidence
      F twoLayers twoSlopes fitLayers fitSlopes shape
  have long : 2 ≤ length :=
    shape.elim (fun h => h.2.2.1.symm ▸ twoLayers) (fun h => h.2.2.1.symm ▸ twoSlopes)
  exact regular_full_three_rows_in_both_orientations rows (fun i => (valid i).1)
    long (fun i => (valid i).2) degrees pair triangle

/-- Using both directions of the quadratic rows gives a literal
cutoff-three witness in cells with doubled row budgets. The product
condition uses the doubled witness mass. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_doubled_quadratic_cells
    (F : Type*) [Field F] [Fintype F] {n p N P layers slopes length degree : ℕ}
    (layerLarge : 40 ≤ layers) (slopeLarge : 40 ≤ slopes)
    (near : (Fintype.card F)^3 ≤ 8*(layers*slopes))
    (fitLayers : layers ≤ Fintype.card F) (fitSlopes : slopes ≤ (Fintype.card F)^2)
    (shape : let q := Fintype.card F
      (N = layers*q^3 ∧ P = slopes*q^3 ∧ length = layers ∧ degree = slopes) ∨
      (N = slopes*q^3 ∧ P = layers*q^3 ∧ length = slopes ∧ degree = layers))
    (nFit : N ≤ n) (nCell : n < N + (Fintype.card F)^3)
    (pFit : 2*P ≤ p) (pCell : p < 2*P + (Fintype.card F)^3) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ rows : Fin (2*P) → List (Fin N), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = 2*degree) ∧
        (∑ i, (rows i).length) = 2*layers*slopes*(Fintype.card F)^3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let q := Fintype.card F
  let W := 2*layers*slopes*q^3
  change n < N+q^3 at nCell
  change p < 2*P+q^3 at pCell
  change q^3 ≤ 8*(layers*slopes) at near
  have qPos : 0 < q := Fintype.card_pos
  have twoLayers : 2 ≤ layers := by omega
  have twoSlopes : 2 ≤ slopes := by omega
  have dims : (N = layers*q^3 ∧ P = slopes*q^3) ∨ (N = slopes*q^3 ∧ P = layers*q^3) :=
    shape.elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩)
  have base : q^3 ≤ N ∧ q^3 ≤ P := by
    have layerWidth : q^3 ≤ layers*q^3 := by
      simpa using Nat.mul_le_mul_right (q^3) (show 1 ≤ layers by omega)
    have slopeWidth : q^3 ≤ slopes*q^3 := by
      simpa using Nat.mul_le_mul_right (q^3) (show 1 ≤ slopes by omega)
    rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨layerWidth, slopeWidth⟩
    · exact ⟨slopeWidth, layerWidth⟩
  have hn : 0 < n := (show 0 < q^3 by positivity).trans_le (base.1.trans nFit)
  have hp : 0 < p := (show 0 < q^3 by positivity).trans_le (by omega)
  obtain ⟨rows, distinct, valid, free, mass, degrees, _⟩ :=
    quadratic_full_three_rows_in_both_orientations F twoLayers twoSlopes fitLayers fitSlopes shape
  have lenLarge : 2 ≤ length :=
    shape.elim (fun h => h.2.2.1.symm ▸ twoLayers) (fun h => h.2.2.1.symm ▸ twoSlopes)
  have balance : N*(2*degree) = W ∧ (2*P)*length = W := by
    rcases shape with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> constructor <;> dsimp [W] <;> ring
  have exactMass : (∑ i, (rows i).length) = W := mass.trans balance.2
  have upperBound (other : Fin p → List (Fin n)) (simple : ∀ i, (other i).Nodup)
      (half : HalfBridgeFree (Before other) 3) : (∑ i, (other i).length) ≤ 4*W := by
    rcases dims with ⟨forwardN, forwardP⟩ | ⟨reverseN, reverseP⟩
    · have doubled : (layers*(2*slopes))*q^3 = W := by dsimp [W]; ring
      rw [← doubled]
      refine half_three_mass_le_four_in_quadratic_cells_of_product
        (layers := layers) (slopes := 2*slopes) qPos layerLarge (by omega) ?_ ?_
        nFit nCell pFit pCell other simple half le_rfl
      · convert near using 1
        ring
      · exact Or.inl ⟨forwardN, by rw [forwardP]; ring⟩
    · have doubled : ((2*layers)*slopes)*q^3 = W := rfl
      rw [← doubled]
      refine half_three_mass_le_four_in_quadratic_cells_of_product
        (layers := 2*layers) (slopes := slopes) qPos (by omega) slopeLarge ?_ ?_
        nFit nCell pFit pCell other simple half le_rfl
      · convert near using 1
        ring
      · exact Or.inr ⟨reverseN, by rw [reverseP]; ring⟩
  obtain ⟨paths, unique, simple, half, maximal, lower, upper, caps⟩ :=
    literal_half_maximum_frozen_full_three_of_smaller_regular_rows rows valid free degrees lenLarge hn hp
      nFit pFit (by omega) (by omega) (by omega) balance upperBound
  exact ⟨paths, unique, simple, half, maximal, rows, distinct, valid, free, degrees,
    exactMass, exactMass.trans_le lower, by rw [exactMass]; exact upper, caps⟩

end OnlineReachabilityPreservers
