import OnlineReachabilityPreservers.ExtremalCopyBounds
import OnlineReachabilityPreservers.QuadraticBudgetFrozenFullThree

/-! Literal cutoff-three comparisons for regular families on a budget grid. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem regular_cell_axis_scale {step n width : ℕ} (large : 40 ≤ width) (upper : n < width*step + step) :
    40*n ≤ 41*(width*step) := by
  have sizes := Nat.mul_le_mul_right (step) large
  have step := Nat.mul_le_mul_left 40 (le_of_lt upper)
  rw [Nat.mul_add] at step
  omega

/-- The cutoff-three mass bound persists when each budget is rounded
up by less than one step from a regular budget grid. -/
theorem half_three_mass_le_four_in_regular_budget_cells {n p N P step layers slopes cutoff : ℕ}
    (stepPos : 0 < step) (layerLarge : 40 ≤ layers) (slopeLarge : 40 ≤ slopes)
    (near : step ≤ 4*(layers*slopes))
    (shape : (N = layers*step ∧ P = slopes*step) ∨ (N = slopes*step ∧ P = layers*step))
    (nFit : N ≤ n) (nCell : n < N + step) (pFit : P ≤ p) (pCell : p < P + step)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(layers*slopes*step) := by
  let W := layers*slopes*step
  have layerPos : 0 < layers := by omega
  have slopePos : 0 < slopes := by omega
  have hn : 0 < n := (show 0 < N by rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity).trans_le nFit
  have hp : 0 < p := (show 0 < P by rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity).trans_le pFit
  have baseProduct : N*P = layers*slopes*step^2 := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have baseVolume : (N*P)^2 ≤ 4*W^3 := calc
    _ = ((layers*slopes)^2*step^3)*step := by rw [baseProduct]; ring
    _ ≤ ((layers*slopes)^2*step^3)*(4*(layers*slopes)) := Nat.mul_le_mul_left _ near
    _ = _ := by dsimp [W]; ring
  have nNear : 40*n ≤ 41*N := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact regular_cell_axis_scale layerLarge nCell
    · exact regular_cell_axis_scale slopeLarge nCell
  have pNear : 40*p ≤ 41*P := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact regular_cell_axis_scale slopeLarge pCell
    · exact regular_cell_axis_scale layerLarge pCell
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
      · exact (Nat.mul_le_mul_right (layers*step) slopeLarge).trans_eq (by dsimp [W]; ring)
      · exact (Nat.mul_le_mul_right (slopes*step) layerLarge).trans_eq (by dsimp [W]; ring)
    · constructor
      · exact (Nat.mul_le_mul_right (slopes*step) layerLarge).trans_eq (by dsimp [W]; ring)
      · exact (Nat.mul_le_mul_right (layers*step) slopeLarge).trans_eq (by dsimp [W]; ring)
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

/-- A regular full-three family certifies the literal cutoff-three comparison
throughout its integer budget cell, under the same product and width bounds
used for the half mass estimate. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_regular_budget_cells
    {n p length total step : ℕ}
    (stepPos : 0 < step) (lengthLarge : 40 ≤ length) (totalLarge : 40 ≤ total)
    (near : step ≤ 4*(length*total))
    (nFit : length*step ≤ n) (nCell : n < (length+1)*step)
    (pFit : total*step ≤ p) (pCell : p < (total+1)*step)
    (rows : Fin (total*step) → List (Fin (length*step))) (distinct : Function.Injective rows)
    (valid : ∀ i, (rows i).Nodup ∧ (rows i).length = length)
    (free : BridgeFree (Before rows) 3)
    (degrees : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ rows : Fin (total*step) → List (Fin (length*step)), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = total) ∧
        (∑ i, (rows i).length) = length*total*step ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let W := length*total*step
  have nBase : step ≤ length*step := by
    simpa using Nat.mul_le_mul_right (step) (show 1 ≤ length by omega)
  have pBase : step ≤ total*step := by
    simpa using Nat.mul_le_mul_right (step) (show 1 ≤ total by omega)
  have hn : 0 < n := stepPos.trans_le (nBase.trans nFit)
  have hp : 0 < p := stepPos.trans_le (pBase.trans pFit)
  rw [Nat.add_mul, one_mul] at nCell pCell
  have balance : (length*step)*total = W ∧ (total*step)*length = W := by constructor <;> dsimp [W] <;> ring
  have upperBound (other : Fin p → List (Fin n)) (otherSimple : ∀ i, (other i).Nodup)
      (half : HalfBridgeFree (Before other) 3) : (∑ i, (other i).length) ≤ 4*W :=
    half_three_mass_le_four_in_regular_budget_cells stepPos lengthLarge totalLarge near
      (Or.inl ⟨rfl,rfl⟩) nFit nCell pFit pCell other otherSimple half le_rfl
  have spare : p-total*step ≤ n := by omega
  have nNear : n ≤ 2*(length*step) := by omega
  have pNear : p ≤ 2*(total*step) := by omega
  obtain ⟨paths, unique, simple, half, maximal, lower, upper, caps⟩ :=
    literal_half_maximum_frozen_full_three_of_smaller_regular_rows rows valid free degrees (by omega)
      hn hp nFit pFit spare nNear pNear balance upperBound
  have mass : (∑ i, (rows i).length) = W := by
    simpa only [fun i => (valid i).2, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] using balance.2
  exact ⟨paths, unique, simple, half, maximal, rows, distinct, valid, free, degrees, mass,
    mass.trans_le lower, by rw [mass]; exact upper, caps⟩

end OnlineReachabilityPreservers
