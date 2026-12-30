import CapBuy
import Schedule31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Balanced
variable {V : Type} [Fintype V] {K R i : ℕ}

def C := Real.exp 32

theorem four : 4 ≤ C := by
  unfold C
  linarith [Real.add_one_le_exp 32]

theorem inflated (hr : 4 ≤ R) (hi : i ≤ 8*R) :
    (factor R i : ℝ) ≤ C * factor (R-4) i := by
  simp only [factor,Nat.sub_add_cancel hr]
  split
  · rw [Nat.cast_one,mul_one];linarith [four]
  push_cast
  have r : (0:ℝ) < R := by positivity
  have v : (R:ℝ)+4 ≤ Real.exp (4/R)*R := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4/R)) r.le
    rwa [add_mul,div_mul_cancel₀ _ r.ne',one_mul,add_comm 4] at this
  refine (pow_le_pow_left₀ (by positivity) v i).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc,div_le_iff₀ r]
  linarith only [show (i:ℝ) ≤ 8*R by exact_mod_cast hi]

theorem trimmed (hr : 4 ≤ R) (i : ℕ) :
    (Promote.weight R i : ℝ) ≤ C * factor (R-4) i := by
  simp only [Promote.weight,factor,Nat.sub_add_cancel hr]
  split
  · rw [Nat.cast_one,mul_one];linarith [four]
  push_cast
  exact mul_le_mul_of_nonneg_right four (by positivity)

theorem bill_bound (G : Graph V) (s : History V) (hk : 2 ≤ K) (_hr : 4 ≤ R)
    (a : ℕ → ℕ) (ha : ∀ i ≤ K, (a i:ℝ) ≤ C * factor (R-4) i) :
    let t := fun i => a i * (if i=K then (pool s i).offDiag.card else
      (pairs G (pool s i) (pool s (i+1))).card)
    (((K+2)*Fintype.card V + 5*t 1 + ∑ i ∈ range (K+1), t i : ℕ):ℝ) ≤
      C * (bill G K (R-4) s:ℝ) := by
  intro t
  have cost (i : ℕ) (hi : i ≤ K) : (t i:ℝ) ≤ C * price G K (R-4) i s := by
    unfold t price
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha i hi) (by positivity)
  unfold bill
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  rw [mul_add,mul_add C,mul_left_comm C (↑(5:ℕ)),mul_sum]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left (cost 1 (by omega))
    (by positivity))) (sum_le_sum fun i h => cost i (by simpa using h))
  exact le_mul_of_one_le_left (by positivity) (by linarith [four])

theorem bounded (G : Graph V) (hn : 0 < Fintype.card V) (hk : 2 ≤ K) (hr : 4 ≤ R)
    (f : History V → ℝ)
    (h : ∀ s, f s ≤ C * (bill G K (R-4) s:ℝ)) :
    chain (p (Fintype.card V) K R) K f ≤
      C*((K+2:ℝ)*Fintype.card V + (K+6:ℝ)*Z (Fintype.card V) K R) := by
  rw [← size_eq hr]
  apply le_trans (Promote.compare _ (rate_ok hn (by unfold sizeTerm;positivity) _) _ h)
  rw [homogeneous]
  exact mul_le_mul_of_nonneg_left (expected_bill G hn hk _) (by linarith [four])
end Balanced
end
