import PolynomialVFT.Derandomize

namespace PolynomialVFT.Conditional
variable {q n D L : ℕ}

theorem growth (D : ℕ) (hq : 0 < q) : (q+D)^q ≤ 4^D*q^q := by
  have hex : Real.exp 1 ≤ 4 := by
    have h := Real.one_sub_le_exp_neg (1/2)
    rw [Real.exp_neg] at h
    have hh := (le_inv_comm₀ (by norm_num : (0:ℝ) < 1-1/2) (Real.exp_pos _)).mp h
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
    norm_num at hh
    nlinarith only [hh,Real.exp_pos (1/2)]
  have hr : (0:ℝ) < q := by positivity
  have h1 : (1 - (-(D:ℝ))/q)^q ≤ 4^D := by
    apply le_trans (Real.one_sub_div_pow_le_exp_neg (by linarith : -(D:ℝ) ≤ q))
    rw [neg_neg,← mul_one (D:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hex _
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (q:ℝ)^q by positivity)
  rw [← mul_pow,sub_mul,div_mul_cancel₀ _ hr.ne',one_mul,sub_neg_eq_add] at h2
  exact_mod_cast h2

/-- A finite test, valid for variable list length k and arbitrary multiplier
1+u. Boundary b is strict, so b = 12D+1 permits exactly 12D collisions. -/
def passes (q n u k b : ℕ) := (q+u)^k * total (active q n) < q^k*(1+u)^b

theorem capacity (hq : 0 < q) (hd : 16 ≤ D) (hs : q ≤ D^3) (hn : n ≤ q^D) :
    passes q n (D-1) (12*q) (12*D+1) := by
  have h : 4^12*q^2 ≤ D^12 := by
    have ht : 4^12 ≤ D^6 := le_trans (by decide) (Nat.pow_le_pow_left hd 6)
    exact (Nat.mul_le_mul ht (Nat.pow_le_pow_left hs 2)).trans (le_of_eq (by ring))
  have he : 4^(12*D)*n^2 ≤ D^(12*D) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
    rw [pow_right_comm q D, pow_mul,← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left h _
  have hg : (q+(D-1))^(12*q) ≤ 4^(12*D)*q^(12*q) := by
    apply (Nat.pow_le_pow_left (show q+(D-1) ≤ q+D by omega) _).trans
    have hh := Nat.pow_le_pow_left (growth D hq) 12
    rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,mul_comm q 12,mul_comm D 12] at hh
    exact hh
  unfold passes
  apply lt_of_le_of_lt (Nat.mul_le_mul hg (active_spec q n).2.1)
  rw [mul_comm (4^(12*D)),mul_assoc,show 1+(D-1)=D by omega]
  exact Nat.mul_lt_mul_of_pos_left
    (he.trans_lt (pow_lt_pow_right₀ (by omega : 1 < D) (by omega))) (by positivity)

theorem selected [NeZero q] (hd : 16 ≤ D) (hs : q ≤ D^3) (hn : n ≤ q^D)
    (hl : n ≤ q*2^L) (x y : Fin n) (he : x ≠ y) :
    count (fun i => base q n (D-1) L (12*q) i x = base q n (D-1) L (12*q) i y) ≤ 12*D :=
  Nat.le_of_lt_succ (sufficient hl (by omega) (capacity (NeZero.pos q) hd hs hn) x y he)

end PolynomialVFT.Conditional
