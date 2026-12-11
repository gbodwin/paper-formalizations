import OnlineReachabilityPreservers.QuadraticBudgetFrozenFullThree

/-! The half-three mass bound for independently restricted quadratic budgets. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Keeping at least half of the layers and half of the slopes of the
quadratic family gives a scale that controls the half-three mass. Both
orientations use the same mass and admit the same comparison factor. -/
theorem half_three_mass_le_four_on_rectangular_quadratic_budgets {n p q layers slopes cutoff : ℕ}
    (large : 36 ≤ q) (manyLayers : q ≤ 2 * layers) (manySlopes : q^2 ≤ 2 * slopes)
    (shape : (n = layers*q^3 ∧ p = slopes*q^3) ∨ (n = slopes*q^3 ∧ p = layers*q^3))
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*(layers*slopes*q^3) := by
  let W := layers*slopes*q^3
  have qPos : 0 < q := by omega
  have layerLarge : 18 ≤ layers := by omega
  have slopeLarge : 18 ≤ slopes := by nlinarith
  have layerPos : 0 < layers := by omega
  have slopePos : 0 < slopes := by omega
  have near : q^3 ≤ 4*(layers*slopes) := calc
    _ = q * q^2 := by ring
    _ ≤ (2*layers)*(2*slopes) := Nat.mul_le_mul manyLayers manySlopes
    _ = _ := by ring
  have hn : 0 < n := by rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity
  have hp : 0 < p := by rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity
  have product : n*p = layers*slopes*q^6 := by rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have volume : (1*(n*p))^2 ≤ 2^2*W^3 := calc
    _ = ((layers*slopes)^2*q^9)*q^3 := by rw [product]; ring
    _ ≤ ((layers*slopes)^2*q^9)*(4*(layers*slopes)) := Nat.mul_le_mul_left _ near
    _ = _ := by dsimp [W]; ring
  have charge : 18*n ≤ W ∧ 18*p ≤ W := by
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · constructor
      · calc
          _ ≤ slopes*(layers*q^3) := Nat.mul_le_mul_right _ slopeLarge
          _ = _ := by dsimp [W]; ring
      · exact (Nat.mul_le_mul_right (slopes*q^3) layerLarge).trans_eq (by dsimp [W]; ring)
    · constructor
      · exact (Nat.mul_le_mul_right (slopes*q^3) layerLarge).trans_eq (by dsimp [W]; ring)
      · calc
          _ ≤ slopes*(layers*q^3) := Nat.mul_le_mul_right _ slopeLarge
          _ = _ := by dsimp [W]; ring
  have pay : 4*(8-1)*0+8*(8*n+p)+24*W ≤ 4*(8-1)*W := by omega
  exact half_three_mass_le_four_of_latest_hit_budget hn hp (divisor := 8) (denominator := 1)
    (numerator := 2) (threshold := 24) (Q := W) (W := W) (loss := 0)
    (by decide) (by decide) volume (by decide) (by simp) pay paths simple half three


/-- The independently restricted quadratic family supplies a literal
cutoff-three witness at its exact rectangular budgets. It keeps at
least a quarter of the literal half maximum and meets every cap at
that maximum's starting averages. -/
theorem localOrderDistinctExtremal_frozen_full_three_at_rectangular_quadratic_budgets
    (F : Type*) [Field F] [Fintype F] (large : 36 ≤ Fintype.card F)
    {n p layers slopes length degree : ℕ}
    (manyLayers : Fintype.card F ≤ 2 * layers)
    (manySlopes : (Fintype.card F)^2 ≤ 2 * slopes)
    (fitLayers : layers ≤ Fintype.card F) (fitSlopes : slopes ≤ (Fintype.card F)^2)
    (shape : let q := Fintype.card F
      (n = layers*q^3 ∧ p = slopes*q^3 ∧ length = layers ∧ degree = slopes) ∨
      (n = slopes*q^3 ∧ p = layers*q^3 ∧ length = slopes ∧ degree = layers)) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
        (∀ i, (rows i).Nodup ∧ (rows i).length = length) ∧
        BridgeFree (Before rows) 3 ∧
        (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = degree) ∧
        (∑ i, (rows i).length) = layers*slopes*(Fintype.card F)^3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧ frozenListCaps n p M rows := by
  let q := Fintype.card F
  change 36 ≤ q at large
  change q ≤ 2 * layers at manyLayers
  change q^2 ≤ 2 * slopes at manySlopes
  have hLayers : 2 ≤ layers := by omega
  have hSlopes : 2 ≤ slopes := by nlinarith
  have layerPos : 0 < layers := by omega
  have slopePos : 0 < slopes := by omega
  have qPos : 0 < q := by omega
  have dims : (n = layers*q^3 ∧ p = slopes*q^3) ∨ (n = slopes*q^3 ∧ p = layers*q^3) :=
    shape.elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩)
  have hn : 0 < n := by rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity
  have hp : 0 < p := by rcases dims with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> positivity
  obtain ⟨rows, distinct, valid, free, mass, degrees, _⟩ :=
    quadratic_full_three_rows_on_slopes_and_layers F hLayers hSlopes fitLayers fitSlopes shape
  have lenPos : 0 < length := shape.elim (fun h => h.2.2.1.symm ▸ layerPos)
    (fun h => h.2.2.1.symm ▸ slopePos)
  have present (i) : rows i ≠ [] ∧ (rows i).Nodup :=
    ⟨List.length_pos_iff.mp ((valid i).2.symm ▸ lenPos), (valid i).1⟩
  have balance : n*degree = p*length ∧ p*length = layers*slopes*q^3 := by
    rcases shape with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> constructor <;> ring
  have upper (other : Fin p → List (Fin n)) (otherSimple : ∀ i, (other i).Nodup)
      (half : HalfBridgeFree (Before other) 3) :
      (∑ i, (other i).length) ≤ 4*(p*length) := by
    rw [balance.2]
    exact half_three_mass_le_four_on_rectangular_quadratic_budgets large manyLayers manySlopes dims
      other otherSimple half le_rfl
  obtain ⟨paths, injective, simple, half, maximal, lower, retain, caps⟩ :=
    literal_half_maximum_frozen_full_three_of_regular_rows hn hp rows distinct present free
      (fun i => (valid i).2) degrees balance.1 upper
  exact ⟨paths, injective, simple, half, maximal, rows, distinct, valid, free, degrees,
    mass.trans balance.2, lower, retain, caps⟩

end OnlineReachabilityPreservers
