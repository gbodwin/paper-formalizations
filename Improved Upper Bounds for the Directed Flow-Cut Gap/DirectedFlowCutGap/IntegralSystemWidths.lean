import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.NatAbs

/-! Explicit reduced numerator and denominator bounds for linear
objectives at a nonsingular integer system. -/
namespace DirectedFlowCutGap.IntegralSystemWidths

open scoped BigOperators Matrix Rat
open Equiv (Perm)

def determinantBound (n B : Nat) : Nat := n.factorial * B^n

theorem det_natAbs_le {n B : Nat} (A : Matrix (Fin n) (Fin n) ℤ)
    (small : ∀ i j, (A i j).natAbs ≤ B) : A.det.natAbs ≤ determinantBound n B := by
  classical
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Perm (Fin n), B^n := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Int.natAbs_mul]
      change ((Perm.sign σ : ℤˣ) : ℤ).natAbs * (∏ i, A (σ i) i).natAbs ≤ B^n
      rw [Int.units_natAbs, one_mul]
      change Int.natAbsHom (∏ i, A (σ i) i) ≤ B^n
      rw [map_prod]
      change (∏ i, (A (σ i) i).natAbs) ≤ B^n
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin n => B) fun i _ => small (σ i) i
    _ = _ := by simp [determinantBound, Fintype.card_perm]

private theorem objective_ratio {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) (b c : Fin n → ℤ)
    (x : Fin n → ℚ) (invertible : A.det ≠ 0)
    (solves : (A.map fun z => (z : ℚ)) *ᵥ x = fun i => (b i : ℚ)) :
    (∑ i, (c i : ℚ) * x i) = (∑ i, c i * (A.updateCol i b).det) /. A.det := by
  classical
  let M := A.map fun z => (z : ℚ)
  let v : Fin n → ℚ := fun i => (b i : ℚ)
  change M *ᵥ x = v at solves
  have hA : (A.det : ℚ) ≠ 0 := by exact_mod_cast invertible
  have hM : M.det ≠ 0 := by simpa only [M, ← Int.cast_det] using hA
  have follows : M.cramer v = M.det • x := by
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, solves]
  have formula (i : Fin n) : ((A.updateCol i b).det : ℚ) = (A.det : ℚ) * x i := by
    have component := congrFun follows i
    change M.cramer v i = M.det * x i at component
    rw [Int.cast_det, Matrix.map_updateCol]
    change (M.updateCol i v).det = (A.det : ℚ) * x i
    rw [← Matrix.cramer_apply]
    simpa only [M, ← Int.cast_det] using component
  rw [Rat.divInt_eq_div, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, formula, mul_left_comm (c i : ℚ) (A.det : ℚ) (x i), mul_div_cancel_left₀ _ hA]

private theorem ratio_width {a d : ℤ} (nonzero : d ≠ 0) :
    (a /. d).num.natAbs ≤ a.natAbs ∧ (a /. d).den ≤ d.natAbs := by
  refine ⟨?_, ?_⟩
  · by_cases zero : a = 0
    · simp [zero]
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a nonzero) zero
  · simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a d) nonzero

theorem objective_width {n B C : Nat} (A : Matrix (Fin n) (Fin n) ℤ) (b c : Fin n → ℤ)
    (x : Fin n → ℚ) (invertible : A.det ≠ 0)
    (solves : (A.map fun z => (z : ℚ)) *ᵥ x = fun i => (b i : ℚ))
    (coeff : ∀ i j, (A i j).natAbs ≤ B) (rhs : ∀ i, (b i).natAbs ≤ B)
    (obj : ∀ i, (c i).natAbs ≤ C) :
    let result := ∑ i, (c i : ℚ) * x i
    result.num.natAbs ≤ n * C * determinantBound n B ∧ result.den ≤ determinantBound n B := by
  dsimp only
  rw [objective_ratio A b c x invertible solves]
  have width := ratio_width (a := ∑ i, c i * (A.updateCol i b).det) invertible
  refine ⟨width.1.trans ?_, width.2.trans (det_natAbs_le A coeff)⟩
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, C * determinantBound n B := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Int.natAbs_mul]
      refine Nat.mul_le_mul (obj j) (det_natAbs_le _ fun i column => ?_)
      rw [Matrix.updateCol_apply]
      split
      · exact rhs i
      · exact coeff i column
    _ = _ := by simp [Finset.sum_const, mul_assoc]

end DirectedFlowCutGap.IntegralSystemWidths
