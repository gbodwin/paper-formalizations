import DirectedFlowCutGap.RationalFacetCandidates
import DirectedFlowCutGap.IntegralSystemWidths

/-! Connect the selected tight constraints of a bounded minimizer to an
integer system, after clearing each row's denominators. -/
namespace DirectedFlowCutGap.RationalTightSystemWidths

open scoped BigOperators Matrix
open RationalFourierMotzkin (Row Satisfies)
open RationalFacetCandidates (boundedCandidates boundedCandidates_minimize_with_tight)

def RowBound {n : Nat} (B : Nat) (row : Row n) : Prop :=
  ∃ scale : ℚ, ∃ coeff : Fin n → ℤ, ∃ rhs : ℤ,
    scale ≠ 0 ∧ (∀ i, (coeff i : ℚ) = scale * row.coeff i) ∧ (rhs : ℚ) = -(scale * row.constant) ∧
    (∀ i, (coeff i).natAbs ≤ B) ∧ rhs.natAbs ≤ B

def Fits (B : Nat) (q : ℚ) : Prop := q.num.natAbs ≤ B ∧ q.den ≤ B

theorem RowBound.mono {n B C : Nat} {row : Row n} (fits : RowBound B row) (le : B ≤ C) : RowBound C row := by
  obtain ⟨d, coeff, rhs, nonzero, values, constant, bounded, rhsBound⟩ := fits
  exact ⟨d, coeff, rhs, nonzero, values, constant, fun i => (bounded i).trans le, rhsBound.trans le⟩

theorem rowBound_of_fits {n B : Nat} (row : Row n) (coeff : ∀ i, Fits B (row.coeff i))
    (constant : Fits B row.constant) : RowBound (B^(n+2)) row := by
  let entry : Option (Fin n) → ℚ := fun i => i.elim row.constant row.coeff
  have individual (i : Option (Fin n)) : Fits B (entry i) := by
    cases i with
    | none => exact constant
    | some j => exact coeff j
  let d := ∏ i, (entry i).den
  have positive : 0 < d := Finset.prod_pos fun i _ => Rat.den_pos (entry i)
  have size : d ≤ B^(n+1) := by
    simpa [d] using
      Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Option (Fin n) => B) fun i _ => (individual i).2
  let numerator (i : Option (Fin n)) : ℤ := (d / (entry i).den : Nat) * (entry i).num
  have value (i : Option (Fin n)) : (numerator i : ℚ) = (d : ℚ) * entry i := by
    have divides : (entry i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (entry j).den) (Finset.mem_univ i)
    have quotient : ((d / (entry i).den : Nat) : ℚ) = (d : ℚ) / (entry i).den := by
      apply (eq_div_iff (by positivity)).mpr
      exact_mod_cast Nat.div_mul_cancel divides
    calc
      _ = ((d : ℚ) / (entry i).den) * (entry i).num := by
        simp only [numerator, Int.cast_mul, Int.cast_natCast, quotient]
      _ = (d : ℚ) * ((entry i).num / (entry i).den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  have width (i : Option (Fin n)) : (numerator i).natAbs ≤ B^(n+2) := by
    simp only [numerator, Int.natAbs_mul, Int.natAbs_natCast]
    rw [pow_succ B (n+1)]
    exact Nat.mul_le_mul ((Nat.div_le_self ..).trans size) (individual i).1
  refine ⟨(d : ℚ), fun i => numerator (some i), -numerator none, by positivity, ?_, ?_, ?_, ?_⟩
  · intro i
    exact value (some i)
  · rw [Int.cast_neg, value none]
    rfl
  · intro i
    exact width (some i)
  · simpa only [Int.natAbs_neg] using width none

private theorem integer_system {n B : Nat} (rows : List (Row n)) (q : Fin n → ℚ)
    (size : rows.length ≤ n) (bounded : ∀ row ∈ rows, RowBound B row)
    (tight : ∀ row ∈ rows, row.eval (fun i => (q i : ℝ)) = 0)
    (unique : ∀ y : Fin n → ℝ, (∀ row ∈ rows, row.eval y = 0) → y = fun i => (q i : ℝ)) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, ∃ b : Fin n → ℤ,
      A.det ≠ 0 ∧ (A.map fun z => (z : ℚ)) *ᵥ q = (fun i => (b i : ℚ)) ∧
      (∀ i j, (A i j).natAbs ≤ B) ∧ ∀ i, (b i).natAbs ≤ B := by
  classical
  let base : Row n := ⟨fun _ => 0, 0⟩
  let row (i : Fin n) := rows[i.val]?.getD base
  have equation (y : Fin n → ℝ) : (∀ i, (row i).eval y = 0) ↔ ∀ r ∈ rows, r.eval y = 0 := by
    constructor
    · intro holds r listed
      obtain ⟨j, inside, rfl⟩ := List.mem_iff_getElem.mp listed
      simpa only [row, List.getElem?_eq_getElem inside, Option.getD_some] using
        holds ⟨j, inside.trans_le size⟩
    · intro holds i
      cases taken : rows[i.val]? with
      | none => simp [row, taken, base, Row.eval]
      | some r =>
        simpa only [row, taken, Option.getD_some] using holds r (List.mem_of_getElem? taken)
  have represented (i : Fin n) : RowBound B (row i) := by
    cases taken : rows[i.val]? with
    | none =>
      rw [show row i = base from by simp only [row, taken, Option.getD_none]]
      exact ⟨1, fun _ => 0, 0, by norm_num, by simp [base], by simp [base], by simp, by simp⟩
    | some r =>
      simpa only [row, taken, Option.getD_some] using bounded r (List.mem_of_getElem? taken)
  choose d a b nonzero coefficients constants coeffBounds rhsBounds using represented
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of a
  let M : Matrix (Fin n) (Fin n) ℝ := A.map fun z => (z : ℝ)
  let rhs : Fin n → ℝ := fun i => (b i : ℝ)
  let x : Fin n → ℝ := fun i => (q i : ℝ)
  have scaleNonzero (i : Fin n) : (d i : ℝ) ≠ 0 := by exact_mod_cast nonzero i
  have coeffReal (i j : Fin n) : (a i j : ℝ) = (d i : ℝ) * ((row i).coeff j : ℝ) := by
    exact_mod_cast coefficients i j
  have constReal (i : Fin n) : (b i : ℝ) = -((d i : ℝ) * ((row i).constant : ℝ)) := by
    exact_mod_cast constants i
  have align (y : Fin n → ℝ) (i : Fin n) : (M *ᵥ y) i - rhs i = (d i : ℝ) * (row i).eval y := by
    change (∑ j, (a i j : ℝ) * y j) - (b i : ℝ) = _
    simp only [coeffReal, constReal, Row.eval, mul_assoc, ← Finset.mul_sum]
    ring
  have criterion (y : Fin n → ℝ) : M *ᵥ y = rhs ↔ ∀ r ∈ rows, r.eval y = 0 := by
    rw [← equation]
    constructor
    · intro fits i
      have sub := sub_eq_zero.mpr (congrFun fits i)
      rw [align] at sub
      exact (mul_eq_zero.mp sub).resolve_left (scaleNonzero i)
    · intro zero
      funext i
      apply sub_eq_zero.mp
      rw [align, zero i, mul_zero]
  have atx : M *ᵥ x = rhs := (criterion x).mpr tight
  have injective : Function.Injective M.mulVec := by
    intro y z same
    have also : M *ᵥ (x + (y - z)) = rhs := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, same, sub_self, add_zero, atx]
    have equal := unique _ ((criterion _).mp also)
    funext i
    have component := congrFun equal i
    change x i + (y i - z i) = x i at component
    linarith
  have detM : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp injective)).ne_zero
  have detA : A.det ≠ 0 := by
    intro zero
    apply detM
    change (A.map fun z => (z : ℝ)).det = 0
    rw [← Int.cast_det, zero, Int.cast_zero]
  refine ⟨A, b, detA, ?_, coeffBounds, rhsBounds⟩
  funext i
  apply Rat.cast_injective (α := ℝ)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    A, M, x, rhs] using congrFun atx i

theorem bounded_minimizer {n B : Nat} (rows : List (Row n)) (c x : Fin n → ℝ) (U : ℝ)
    (boxed : ∀ y, Satisfies rows y → ∀ i, -U ≤ y i ∧ y i ≤ U)
    (valid : Satisfies rows x) (bounded : ∀ row ∈ rows, RowBound B row) :
    ∃ q ∈ boundedCandidates rows, (∑ i, c i * (q i : ℝ)) ≤ (∑ i, c i * x i) ∧
      ∀ (C : Nat) (objective : Fin n → ℤ), (∀ i, (objective i).natAbs ≤ C) →
        let value := ∑ i, (objective i : ℚ) * q i
        value.num.natAbs ≤ n * C * IntegralSystemWidths.determinantBound n B ∧
          value.den ≤ IntegralSystemWidths.determinantBound n B := by
  obtain ⟨q, listed, lower, tightRows, subset, small, atq, unique⟩ :=
    boundedCandidates_minimize_with_tight rows c x U boxed valid
  obtain ⟨A, b, det, solves, entries, rhs⟩ := integer_system tightRows q small
    (fun row present => bounded row (subset.subset present)) atq unique
  refine ⟨q, listed, lower, fun C objective fits => ?_⟩
  exact IntegralSystemWidths.objective_width A b objective q det solves entries rhs fits

theorem minimum_width {n B C : Nat} (rows : List (Row n)) (c : Fin n → ℤ) (U : ℝ)
    (boxed : ∀ y, Satisfies rows y → ∀ i, -U ≤ y i ∧ y i ≤ U)
    (bounded : ∀ row ∈ rows, RowBound B row) (fits : ∀ i, (c i).natAbs ≤ C)
    {value : ℚ} (minimum : ((boundedCandidates rows).map (fun q => ∑ i, (c i : ℚ) * q i)).min? = some value) :
    value.num.natAbs ≤ n * C * IntegralSystemWidths.determinantBound n B ∧
      value.den ≤ IntegralSystemWidths.determinantBound n B := by
  obtain ⟨x, listed, theValue⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp minimum).1
  have valid := RationalFourierMotzkin.rational_to_real rows x (RationalFacetCandidates.candidates_sound rows x
    (RationalFacetCandidates.boundedCandidates_subset rows listed))
  obtain ⟨q, member, lower, width⟩ := bounded_minimizer rows (fun i => (c i : ℝ)) (fun i => (x i : ℝ)) U
    boxed valid bounded
  have rationalLower : (∑ i, (c i : ℚ) * q i) ≤ (∑ i, (c i : ℚ) * x i) := by exact_mod_cast lower
  have enough : value ≤ (∑ i, (c i : ℚ) * q i) :=
    (List.min?_eq_some_iff.mp minimum).2 _ (List.mem_map.mpr ⟨q, member, rfl⟩)
  rw [theValue] at rationalLower
  rw [le_antisymm enough rationalLower]
  exact width C c fits

end DirectedFlowCutGap.RationalTightSystemWidths
