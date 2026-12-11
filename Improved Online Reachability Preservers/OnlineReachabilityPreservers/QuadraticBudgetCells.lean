import OnlineReachabilityPreservers.RectangularQuadraticHalfMass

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

private theorem cell_axis_scale {q n rows : ℕ} (large : 40 ≤ rows) (upper : n < rows*q^3 + q^3) :
    40*n ≤ 41*(rows*q^3) := by
  have sizes := Nat.mul_le_mul_right (q^3) large
  have step := Nat.mul_le_mul_left 40 (le_of_lt upper)
  rw [Nat.mul_add] at step
  omega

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
  let W := layers*slopes*q^3
  have layerPos : 0 < layers := by omega
  have slopePos : 0 < slopes := by omega
  have hn : 0 < n := (show 0 < N by rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity).trans_le nFit
  have hp : 0 < p := (show 0 < P by rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity).trans_le pFit
  have baseProduct : N*P = layers*slopes*q^6 := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have baseVolume : (N*P)^2 ≤ 4*W^3 := calc
    _ = ((layers*slopes)^2*q^9)*q^3 := by rw [baseProduct]; ring
    _ ≤ ((layers*slopes)^2*q^9)*(4*(layers*slopes)) := Nat.mul_le_mul_left _ near
    _ = _ := by dsimp [W]; ring
  have nNear : 40*n ≤ 41*N := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cell_axis_scale layerLarge nCell
    · exact cell_axis_scale slopeLarge nCell
  have pNear : 40*p ≤ 41*P := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cell_axis_scale slopeLarge pCell
    · exact cell_axis_scale layerLarge pCell
  have productNear : 40^2*(n*p) ≤ 41^2*(N*P) := calc
    _ = (40*n)*(40*p) := by ring
    _ ≤ (41*N)*(41*P) := Nat.mul_le_mul nNear pNear
    _ = _ := by ring
  have volume : (4*(n*p))^2 ≤ 9^2*W^3 := by
    apply Nat.le_of_mul_le_mul_left (c := 40^4) _ (by decide)
    calc
      _ = 16*(40^2*(n*p))^2 := by ring
      _ ≤ 16*(41^2*(N*P))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left productNear 2)
      _ = (16*41^4)*(N*P)^2 := by ring
      _ ≤ (16*41^4)*(4*W^3) := Nat.mul_le_mul_left _ baseVolume
      _ = (16*41^4*4)*W^3 := by ring
      _ ≤ (40^4*9^2)*W^3 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have baseCharge : 40*N ≤ W ∧ 40*P ≤ W := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · constructor
      · exact (Nat.mul_le_mul_right (layers*q^3) slopeLarge).trans_eq (by dsimp [W]; ring)
      · exact (Nat.mul_le_mul_right (slopes*q^3) layerLarge).trans_eq (by dsimp [W]; ring)
    · constructor
      · exact (Nat.mul_le_mul_right (slopes*q^3) layerLarge).trans_eq (by dsimp [W]; ring)
      · exact (Nat.mul_le_mul_right (layers*q^3) slopeLarge).trans_eq (by dsimp [W]; ring)
  have nCharge : 1600*n ≤ 41*W := calc
    _ = 40*(40*n) := by ring
    _ ≤ 40*(41*N) := Nat.mul_le_mul_left _ nNear
    _ = 41*(40*N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ baseCharge.1
  have pCharge : 1600*p ≤ 41*W := calc
    _ = 40*(40*p) := by ring
    _ ≤ 40*(41*P) := Nat.mul_le_mul_left _ pNear
    _ = 41*(40*P) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ baseCharge.2
  have pay : 4*(8-1)*0+8*(8*n+p)+26*W ≤ 4*(8-1)*W := by omega
  exact half_three_mass_le_four_of_latest_hit_budget hn hp (divisor := 8) (denominator := 4)
    (numerator := 9) (threshold := 26) (Q := W) (W := W) (loss := 0)
    (by decide) (by decide) volume (by decide) (by simp) pay paths simple half three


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

/-- A smaller regular full-three family can be compared with the
literal half maximum at enlarged budgets. Singletons supply any
missing rows of the benchmark, while the original regular family
supplies the frozen caps. -/
theorem literal_half_maximum_frozen_full_three_of_smaller_regular_rows
    {n p N P length degree W : ℕ} (rows : Fin P → List (Fin N))
    (valid : ∀ i, (rows i).Nodup ∧ (rows i).length = length)
    (free : BridgeFree (Before rows) 3)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree)
    (lengthLarge : 2 ≤ length) (positiveN : 0 < n) (positiveP : 0 < p)
    (nFit : N ≤ n) (pFit : P ≤ p) (spare : p-P ≤ n)
    (nNear : n ≤ 2*N) (pNear : p ≤ 2*P)
    (balance : N*degree = W ∧ P*length = W)
    (upperBound : ∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) →
      HalfBridgeFree (Before other) 3 → (∑ i, (other i).length) ≤ 4*W) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      W ≤ M ∧ M ≤ 4*W ∧ frozenListCaps n p M rows := by
  have longRow (i) : 2 ≤ (rows i).length := (valid i).2.symm ▸ lengthLarge
  obtain ⟨padded, injective, paddedValid, paddedFree, paddedMass⟩ :=
    exists_literal_full_disjoint_copies_with_singletons (t := 1)
      rows (fun i => (valid i).1) longRow (by decide) free
      (by simpa using nFit) (by simpa using pFit) (by simpa using spare)
  obtain ⟨paths, unique, simple, half, maximal, _, _⟩ := localOrderDistinctExtremal_isDense (k := 3) true positiveP
    ⟨padded, injective, paddedValid, paddedFree.halfFree⟩
  let M := ∑ i, (paths i).length
  have exactMass : (∑ i, (rows i).length) = W := by
    simpa only [fun i => (valid i).2, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] using balance.2
  have lower : W ≤ M := by
    rw [← exactMass]
    simpa only [one_mul] using paddedMass.trans (maximal padded injective paddedValid paddedFree.halfFree)
  have upper : M ≤ 4*W := upperBound paths (fun i => (simple i).2) half
  have interval {B b width : ℕ} (bPos : 0 < b) (fit : B ≤ b) (near : b ≤ 2*B) (vol : B*width = W) :
      (M:ℝ)/(4*(b:ℝ)) ≤ width ∧ (width:ℝ) ≤ 4*(M:ℝ)/b := by
    have boundLow : W ≤ b*width := vol.symm.trans_le (Nat.mul_le_mul_right _ fit)
    have boundHigh : b*width ≤ 2*W := by
      simpa only [Nat.mul_assoc, vol] using Nat.mul_le_mul_right width near
    have lowerReal : (M:ℝ) ≤ 4*((b:ℝ)*width) := by
      exact_mod_cast upper.trans (Nat.mul_le_mul_left 4 boundLow)
    have upperNat : b*width ≤ 4*M := by omega
    have upperReal : (b:ℝ)*width ≤ 4*(M:ℝ) := by exact_mod_cast upperNat
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ (Nat.cast_pos.mpr bPos)).mpr ?_⟩
    · convert lowerReal using 1
      ring
    · simpa only [mul_comm (width:ℝ)] using upperReal
  have caps : frozenListCaps n p M rows := by
    simp only [frozenListCaps, degrees, fun i => (valid i).2]
    exact ⟨fun _ => interval positiveN nFit nNear balance.1, fun _ => interval positiveP pFit pNear balance.2⟩
  exact ⟨paths, unique, simple, half, maximal, lower, upper, caps⟩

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
