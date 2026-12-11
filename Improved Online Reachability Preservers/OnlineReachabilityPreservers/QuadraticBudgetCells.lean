import OnlineReachabilityPreservers.RectangularQuadraticHalfMass
import OnlineReachabilityPreservers.RegularBudgetCells

/-! Literal cutoff-three witnesses throughout the integer cells between quadratic budgets. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A positive grid step covers every integer budget between its
first retained cell and the end of its last retained cell. -/
theorem exists_budget_cell_iff {budget step lower upper : ℕ} (positive : 0 < step) :
    (∃ i, lower ≤ i ∧ i ≤ upper ∧ i*step ≤ budget ∧ budget < i*step+step) ↔
      lower*step ≤ budget ∧ budget < (upper+1)*step := by
  constructor
  · rintro ⟨i, lo, hi, fit, small⟩
    refine ⟨(Nat.mul_le_mul_right _ lo).trans fit, small.trans_le ?_⟩
    calc
      _ = (i+1)*step := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right hi 1)
  · rintro ⟨lo, hi⟩
    refine ⟨budget/step, (Nat.le_div_iff_mul_le positive).mpr lo, ?_, Nat.div_mul_le_self _ _, ?_⟩
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr hi)
    · simpa only [Nat.mul_comm, Nat.mul_add, Nat.mul_one] using Nat.lt_mul_div_succ budget positive

/-- Express the quadratic cells as ordinary integer budget ranges.
Either orientation has one interval for the layer count and one for
the slope count. -/
theorem exists_rectangular_quadratic_cell_of_ranges {q n p : ℕ} (positive : 0 < q)
    (range : (((q+1)/2)*q^3 ≤ n ∧ n < (q+1)*q^3 ∧
        ((q^2+1)/2)*q^3 ≤ p ∧ p < (q^2+1)*q^3) ∨
      (((q+1)/2)*q^3 ≤ p ∧ p < (q+1)*q^3 ∧
        ((q^2+1)/2)*q^3 ≤ n ∧ n < (q^2+1)*q^3)) :
    ∃ layers slopes N P : ℕ, q ≤ 2*layers ∧ layers ≤ q ∧
      q^2 ≤ 2*slopes ∧ slopes ≤ q^2 ∧
      ((N = layers*q^3 ∧ P = slopes*q^3) ∨ (N = slopes*q^3 ∧ P = layers*q^3)) ∧
      N ≤ n ∧ n < N+q^3 ∧ P ≤ p ∧ p < P+q^3 := by
  have step : 0 < q^3 := by positivity
  rcases range with ⟨nl, nu, pl, pu⟩ | ⟨pl, pu, nl, nu⟩
  · obtain ⟨layers, layerLo, layerHi, nf, nc⟩ := (exists_budget_cell_iff step).mpr ⟨nl, nu⟩
    obtain ⟨slopes, slopeLo, slopeHi, pf, pc⟩ := (exists_budget_cell_iff step).mpr ⟨pl, pu⟩
    exact ⟨layers, slopes, _, _, by omega, layerHi, by omega, slopeHi,
      Or.inl ⟨rfl, rfl⟩, nf, nc, pf, pc⟩
  · obtain ⟨layers, layerLo, layerHi, pf, pc⟩ := (exists_budget_cell_iff step).mpr ⟨pl, pu⟩
    obtain ⟨slopes, slopeLo, slopeHi, nf, nc⟩ := (exists_budget_cell_iff step).mpr ⟨nl, nu⟩
    exact ⟨layers, slopes, _, _, by omega, layerHi, by omega, slopeHi,
      Or.inr ⟨rfl, rfl⟩, nf, nc, pf, pc⟩

/-- The cutoff-three mass bound persists when each budget is rounded
up by less than one quadratic coordinate layer. -/
theorem half_three_mass_le_four_in_quadratic_cells_of_product {n p N P q layers slopes cutoff : ℕ}
    (qPos : 0 < q) (layerLarge : 40 ≤ layers) (slopeLarge : 40 ≤ slopes)
    (near : q^3 ≤ 4*(layers*slopes))
    (shape : (N = layers*q^3 ∧ P = slopes*q^3) ∨ (N = slopes*q^3 ∧ P = layers*q^3))
    (nFit : N ≤ n) (nCell : n < N + q^3) (pFit : P ≤ p) (pCell : p < P + q^3)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(layers*slopes*q^3) := by
  exact half_three_mass_le_four_in_regular_budget_cells
    (pow_pos qPos 3) layerLarge slopeLarge near shape nFit nCell pFit pCell paths simple half three

/-- The cutoff-three mass bound persists when each budget is rounded
up by less than one quadratic coordinate layer. -/
theorem half_three_mass_le_four_in_rectangular_quadratic_cells {n p N P q layers slopes cutoff : ℕ}
    (large : 80 ≤ q) (manyLayers : q ≤ 2 * layers) (manySlopes : q^2 ≤ 2 * slopes)
    (shape : (N = layers*q^3 ∧ P = slopes*q^3) ∨ (N = slopes*q^3 ∧ P = layers*q^3))
    (nFit : N ≤ n) (nCell : n < N + q^3) (pFit : P ≤ p) (pCell : p < P + q^3)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(layers*slopes*q^3) := by
  have qPos : 0 < q := by omega
  have layerLarge : 40 ≤ layers := by omega
  have slopeLarge : 40 ≤ slopes := by nlinarith
  have near : q^3 ≤ 4*(layers*slopes) := calc
    _ = q*q^2 := by ring
    _ ≤ (2*layers)*(2*slopes) := Nat.mul_le_mul manyLayers manySlopes
    _ = _ := by ring
  exact half_three_mass_le_four_in_quadratic_cells_of_product qPos layerLarge slopeLarge near
    shape nFit nCell pFit pCell paths simple half three

/-- The cutoff-three literal comparison extends from a restricted
quadratic budget pair to all integer budgets in the next coordinate
cell. The full witness is the regular grid family. Singletons are used
only to compare its mass with the exact-count half maximum. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_quadratic_cells_of_product
    (F : Type*) [Field F] [Fintype F]
    {n p N P layers slopes length degree : ℕ}
    (layerLarge : 40 ≤ layers) (slopeLarge : 40 ≤ slopes)
    (near : (Fintype.card F)^3 ≤ 4*(layers*slopes))
    (fitLayers : layers ≤ Fintype.card F) (fitSlopes : slopes ≤ (Fintype.card F)^2)
    (shape : let q := Fintype.card F
      (N = layers*q^3 ∧ P = slopes*q^3 ∧ length = layers ∧ degree = slopes) ∨
      (N = slopes*q^3 ∧ P = layers*q^3 ∧ length = slopes ∧ degree = layers))
    (nFit : N ≤ n) (nCell : n < N + (Fintype.card F)^3)
    (pFit : P ≤ p) (pCell : p < P + (Fintype.card F)^3) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ rows : Fin P → List (Fin N), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree) ∧
        (∑ i, (rows i).length) = layers*slopes*(Fintype.card F)^3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let q := Fintype.card F
  let W := layers*slopes*q^3
  change n < N+q^3 at nCell
  change p < P+q^3 at pCell
  have hLayers : 2 ≤ layers := by omega
  have hSlopes : 2 ≤ slopes := by omega
  have qPos : 0 < q := Fintype.card_pos
  have dims : (N = layers*q^3 ∧ P = slopes*q^3) ∨ (N = slopes*q^3 ∧ P = layers*q^3) :=
    shape.elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩)
  have base : q^3 ≤ N ∧ q^3 ≤ P := by
    have h₁ : q^3 ≤ layers*q^3 := by simpa using Nat.mul_le_mul_right (q^3) (show 1 ≤ layers by omega)
    have h₂ : q^3 ≤ slopes*q^3 := by simpa using Nat.mul_le_mul_right (q^3) (show 1 ≤ slopes by omega)
    rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h₁, h₂⟩
    · exact ⟨h₂, h₁⟩
  have hn : 0 < n := (show 0 < q^3 by positivity).trans_le (base.1.trans nFit)
  have hp : 0 < p := (show 0 < q^3 by positivity).trans_le (base.2.trans pFit)
  obtain ⟨rows, distinct, valid, free, mass, degrees, _⟩ :=
    quadratic_full_three_rows_on_slopes_and_layers F hLayers hSlopes fitLayers fitSlopes shape
  have shapeLength : 2 ≤ length :=
    shape.elim (fun h => h.2.2.1.symm ▸ hLayers) (fun h => h.2.2.1.symm ▸ hSlopes)
  have balance : N*degree = W ∧ P*length = W := by
    rcases shape with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> constructor <;> dsimp [W] <;> ring
  have exactMass : (∑ i, (rows i).length) = W := mass.trans balance.2
  have upperBound (other : Fin p → List (Fin n)) (simple : ∀ i, (other i).Nodup)
      (half : HalfBridgeFree (Before other) 3) : (∑ i, (other i).length) ≤ 4*W :=
    half_three_mass_le_four_in_quadratic_cells_of_product qPos layerLarge slopeLarge near dims nFit nCell pFit pCell
      other simple half le_rfl
  obtain ⟨paths, unique, simple, half, maximal, lower, upper, caps⟩ :=
    literal_half_maximum_frozen_full_three_of_smaller_regular_rows rows valid free degrees shapeLength
      hn hp nFit pFit (by omega) (by omega) (by omega) balance upperBound
  exact ⟨paths, unique, simple, half, maximal, rows, distinct, valid, free, degrees,
    exactMass, exactMass.trans_le lower, by rw [exactMass]; exact upper, caps⟩

/-- The cutoff-three literal comparison extends from a restricted
quadratic budget pair to all integer budgets in the next coordinate
cell. The full witness is the regular grid family. Singletons are used
only to compare its mass with the exact-count half maximum. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_rectangular_quadratic_cells
    (F : Type*) [Field F] [Fintype F] (large : 80 ≤ Fintype.card F)
    {n p N P layers slopes length degree : ℕ}
    (manyLayers : Fintype.card F ≤ 2 * layers)
    (manySlopes : (Fintype.card F)^2 ≤ 2 * slopes)
    (fitLayers : layers ≤ Fintype.card F) (fitSlopes : slopes ≤ (Fintype.card F)^2)
    (shape : let q := Fintype.card F
      (N = layers*q^3 ∧ P = slopes*q^3 ∧ length = layers ∧ degree = slopes) ∨
      (N = slopes*q^3 ∧ P = layers*q^3 ∧ length = slopes ∧ degree = layers))
    (nFit : N ≤ n) (nCell : n < N + (Fintype.card F)^3)
    (pFit : P ≤ p) (pCell : p < P + (Fintype.card F)^3) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ rows : Fin P → List (Fin N), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree) ∧
        (∑ i, (rows i).length) = layers*slopes*(Fintype.card F)^3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let q := Fintype.card F
  change 80 ≤ q at large
  change q ≤ 2*layers at manyLayers
  change q^2 ≤ 2*slopes at manySlopes
  have hLayer : 40 ≤ layers := by omega
  have hSlope : 40 ≤ slopes := by nlinarith
  have near : q^3 ≤ 4*(layers*slopes) := calc
    _ = q*q^2 := by ring
    _ ≤ (2*layers)*(2*slopes) := Nat.mul_le_mul manyLayers manySlopes
    _ = _ := by ring
  exact localOrderDistinctExtremal_frozen_full_three_in_quadratic_cells_of_product F
    hLayer hSlope near fitLayers fitSlopes shape nFit nCell pFit pCell

end OnlineReachabilityPreservers
