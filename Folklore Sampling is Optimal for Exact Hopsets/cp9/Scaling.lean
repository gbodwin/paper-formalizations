import Tail
namespace BH.Sample
open Real

theorem exp_hit {r L m : ℕ} (hr : 0 < r) (hL : L ≤ r)
    (h : 2*(r:ℝ)*log r < m*L) : r*r*(r-L)^m < r^m := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hrL : (0:ℝ) ≤ (r:ℝ)-L := sub_nonneg.mpr (by exact_mod_cast hL)
  let a : ℝ := -(L:ℝ)/r
  have ub : (r:ℝ)-L ≤ r*exp a := by
    have eq : (r:ℝ)-L = r*(a+1) := by unfold a; field_simp; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) hr'.le
  have small : (r:ℝ)*r*(exp a)^m < 1 := by
    rw [← exp_nat_mul,show (r:ℝ)*r = exp (2*log r) by
      rw [two_mul,exp_add,exp_log hr'],← exp_add,← exp_zero,exp_lt_exp]
    apply lt_of_mul_lt_mul_right _ hr'.le
    unfold a
    have eq : (m:ℝ)*(-(L:ℝ)/r)*r = -(m*L : ℝ) := by field_simp
    linarith
  have res : (r:ℝ)*r*((r:ℝ)-L)^m < (r:ℝ)^m := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrL ub m) (by positivity))
    rw [mul_pow]
    linarith only [mul_lt_mul_of_pos_right small (pow_pos hr' m)]
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hL,Nat.cast_pow]
  exact res

noncomputable def chunk (n : ℕ) (x : ℝ) := ⌊16*x*log n/3⌋₊

theorem chunk_bound {n : ℕ} {x : ℝ} (hn : 2 ≤ n) (hx : 1 ≤ x)
    (big : 16*x*log n < (n:ℝ)) :
    1 ≤ chunk n x ∧ 2*(n:ℝ)*log n < (↑(n/⌈x⌉₊):ℝ)*chunk n x ∧
    3*(chunk n x:ℝ) ≤ 16*x*log n := by
  let m := n/⌈x⌉₊
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have l2 : (1:ℝ)/2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have ln : (1:ℝ)/2 ≤ log n := l2.trans (log_le_log (by norm_num) hn')
  have hl : (3:ℝ)/2 ≤ log n := by
    have h8 : (2:ℝ)^3 ≤ n := by nlinarith
    have := log_le_log (by norm_num) h8
    rw [Real.log_pow] at this
    norm_num at this
    linarith
  have hL : (chunk n x:ℝ) ≤ 16*x*log n/3 :=
    Nat.floor_le (by have : 0 < log n := by linarith
                     have : 0 < x := by linarith
                     positivity)
  refine ⟨Nat.le_floor (by norm_num; nlinarith),?_,by linarith⟩
  have hk := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have hmk : (n:ℝ) < (⌈x⌉₊:ℝ)*((m:ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ n (Nat.ceil_pos.mpr (show 0 < x by linarith))
  have hm : (n:ℝ) < 2*x*((m:ℝ)+1) := by
    apply lt_of_lt_of_le hmk
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have lower : 16*x*log n/3 < (chunk n x:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ := mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (α:=ℝ) (chunk n x))
  have h₂ := mul_lt_mul_of_pos_left lower (show (0:ℝ) < n by linarith)
  have h₃ := mul_le_mul_of_nonneg_left (show 3*(chunk n x:ℝ) ≤ n by linarith)
    (show 0 ≤ x by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hl (show 0 ≤ x*(n:ℝ) by nlinarith)
  have h₅ := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) n)
  change 2*(n:ℝ)*log n < (m:ℝ)*chunk n x
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*x by linarith)
  linarith only [h₁,h₂,h₃,h₄,h₅]

end BH.Sample
#print axioms BH.Sample.chunk_bound
