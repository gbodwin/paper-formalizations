import DirectedFlowCutGap.RationalFourierMotzkin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Check affine feasibility and infeasibility certificates without
searching the solution space. -/
namespace DirectedFlowCutGap.RationalLPCertificate

open scoped BigOperators
open RationalFourierMotzkin (Row Satisfies solve)

def primal {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ) : Bool :=
  rows.all fun row => decide (0 ≤ row.eval x)

theorem primal_iff {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ) :
    primal rows x = true ↔ Satisfies rows x := by
  simp [primal,Satisfies,List.all_eq_true]

private def constant {n : ℕ} (rows : List (Row n)) (weights : Fin rows.length → ℚ) : ℚ :=
  ∑ i, weights i * (rows.get i).constant

private def coefficient {n : ℕ} (rows : List (Row n)) (weights : Fin rows.length → ℚ) (j : Fin n) : ℚ :=
  ∑ i, weights i * (rows.get i).coeff j

def dual {n : ℕ} (rows : List (Row n)) (weights : Fin rows.length → ℚ) : Bool :=
  decide ((∀ i, 0 ≤ weights i) ∧ (∀ j, coefficient rows weights j = 0) ∧ constant rows weights < 0)

private theorem combine {n : ℕ} (rows : List (Row n)) (weights : Fin rows.length → ℚ) (x : Fin n → ℚ) :
    (∑ i, weights i * (rows.get i).eval x) =
      constant rows weights + ∑ j, coefficient rows weights j * x j := by
  simp only [Row.eval,Rat.cast_id,mul_add,Finset.sum_add_distrib,constant,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [coefficient,Finset.sum_mul,mul_assoc]

theorem dual_sound {n : ℕ} (rows : List (Row n)) (weights : Fin rows.length → ℚ)
    (accepted : dual rows weights = true) (x : Fin n → ℚ) : ¬ Satisfies rows x := by
  intro valid
  obtain ⟨nonnegative,vanishes,below⟩ := of_decide_eq_true accepted
  have sum : 0 ≤ ∑ i, weights i * (rows.get i).eval x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (nonnegative i) (valid _ (List.get_mem ..)))
  rw [combine] at sum
  simp only [vanishes,zero_mul,Finset.sum_const_zero,add_zero] at sum
  exact (not_lt_of_ge sum) below

theorem primal_accepts {n : ℕ} (rows : List (Row n)) (x : Fin n → ℚ)
    (accepted : primal rows x = true) : (solve n rows).isSome :=
  RationalFourierMotzkin.solve_complete rows x ((primal_iff rows x).mp accepted)

theorem dual_rejects {n : ℕ} (rows : List (Row n)) (weights : Fin rows.length → ℚ)
    (accepted : dual rows weights = true) : (solve n rows).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp yes
  exact dual_sound rows weights accepted x (RationalFourierMotzkin.solve_sound rows x found)

end DirectedFlowCutGap.RationalLPCertificate
