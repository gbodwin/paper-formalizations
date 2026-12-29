import PolynomialVFT.SelectionWitness

namespace PolynomialVFT.Conditional
variable {q n D a : ℕ}

theorem four_exp : Real.exp 1 ^ 4 ≤ 55 := by
  have h := Real.one_sub_le_exp_neg (1/512)
  rw [Real.exp_neg] at h
  have hh := (le_inv_comm₀ (by norm_num : (0:ℝ) < 1-1/512) (Real.exp_pos _)).mp h
  have he : Real.exp (1/512) ≤ 512/511 := hh.trans (by norm_num)
  rw [← Real.exp_nat_mul, show (4:ℕ)*(1:ℝ) = (2048:ℕ)*(1/512:ℝ) by norm_num,
    Real.exp_nat_mul]
  apply (pow_le_pow_left₀ (Real.exp_pos _).le he _).trans
  rw [show 2048 = 128*16 by decide,pow_mul]
  have h0 : ((512:ℝ)/511)^128 ≤ 12844/10000 := by norm_num
  exact (pow_le_pow_left₀ (by positivity) h0 16).trans (by norm_num)

theorem quartet (u : ℕ) (hq : 0 < q) : (q+u)^(4*q) ≤ 55^u*q^(4*q) := by
  have hr : (0:ℝ) < q := by positivity
  have h1 := Real.one_sub_div_pow_le_exp_neg (by linarith : -(u:ℝ) ≤ q)
  rw [neg_neg,← mul_one (u:ℝ),Real.exp_nat_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (q:ℝ)^q by positivity)
  rw [← mul_pow,sub_mul,div_mul_cancel₀ _ hr.ne',one_mul,sub_neg_eq_add] at h2
  have h3 := pow_le_pow_left₀ (by positivity) h2 4
  rw [mul_pow,pow_right_comm (Real.exp 1),← pow_mul (_ + _),← pow_mul (q:ℝ),mul_one,mul_comm q 4] at h3
  exact_mod_cast h3.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) four_exp u) (by positivity))

theorem quartet_capacity (hq : 0 < q) (hd : 2 ≤ D)
    (h : (55^(D-1))^a*n^2 ≤ D^(4*a*D)) :
    passes q n (D-1) (4*a*q) (4*a*D+1) := by
  have hg := Nat.pow_le_pow_left (quartet (D-1) hq) a
  rw [mul_pow,← pow_mul,← pow_mul q,show 4*q*a = 4*a*q by ring] at hg
  unfold passes
  apply lt_of_le_of_lt (Nat.mul_le_mul hg (active_spec q n).2.1)
  rw [mul_comm ((55^(D-1))^a),mul_assoc,show 1+(D-1)=D by omega]
  exact Nat.mul_lt_mul_of_pos_left
    (h.trans_lt (pow_lt_pow_right₀ (by omega : 1 < D) (by omega))) (by positivity)

theorem five (hd : 5 ≤ D) : 55^(D-1) ≤ D^(2*D) := by
  by_cases h : D < 8
  · interval_cases D <;> decide
  rw [pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 55) (Nat.sub_le D 1)).trans
    (Nat.pow_le_pow_left (by nlinarith) _)

theorem scalable (hd : 5 ≤ D) (hs : q ≤ D^a) (hn : n ≤ q^D) :
    (55^(D-1))^a*n^2 ≤ D^(4*a*D) := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (five hd) a)
    (Nat.pow_le_pow_left (hn.trans (Nat.pow_le_pow_left hs D)) 2)
  rw [← pow_mul D,← pow_mul _ D 2,← pow_mul D,← pow_add,show 2*D*a+a*(D*2) = 4*a*D by ring] at h
  exact h

theorem threshold (hs : 55^a*q^2 ≤ D^(4*a)) (hn : n ≤ q^D) :
    (55^(D-1))^a*n^2 ≤ D^(4*a*D) := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 55) (Nat.sub_le D 1)
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hh a) (Nat.pow_le_pow_left hn 2))
  rw [pow_right_comm q D,pow_right_comm 55 D,← mul_pow,pow_mul D (4*a)]
  exact Nat.pow_le_pow_left hs _

theorem logarithmic_scale (hd : 2 ≤ D) (hn : n ≤ q^D) :
    (55^(D-1))^(2*Nat.clog 2 q)*n^2 ≤ D^(4*(2*Nat.clog 2 q)*D) := by
  have h : 55^(D-1)*2^D ≤ D^(4*D) := by
    by_cases h : D < 4
    · interval_cases D <;> decide
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 55)
      (Nat.sub_le D 1))).trans
    rw [← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (le_trans (show 55*2 ≤ 4^4 by decide)
      (Nat.pow_le_pow_left (by omega) _)) _
  let r := Nat.clog 2 q
  have hh := Nat.pow_le_pow_left h (2*r)
  rw [mul_pow,← pow_mul 2,← pow_mul D,show 4*D*(2*r) = 4*(2*r)*D by ring] at hh
  apply le_trans _ hh
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.pow_le_pow_left (hn.trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) q) D)) 2)
  rw [← pow_mul,← pow_mul,show Nat.clog 2 q*(D*2)=D*(2*r) by unfold r; ring]

theorem space {c : ℕ} (h : 4*c+2 ≤ q) : c*q ≤ (q/2)^2 := by
  have hl : 2*c+1 ≤ q/2 := by omega
  have ht := Nat.mul_le_mul_left c (show q ≤ 2*(q/2)+1 by omega)
  nlinarith only [ht,hl,Nat.mul_le_mul_right (q/2) hl]

theorem log_space (hq : 290 ≤ q) : 4*(2*Nat.clog 2 q)*q ≤ (q/2)^2 := by
  have bound (k : ℕ) (hk : 9 ≤ k) : 32*(k+1)+1 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  apply space
  by_cases h : Nat.clog 2 q ≤ 9
  · omega
  have he := bound (Nat.clog 2 q-1) (by omega)
  have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < q)
  rw [Nat.pred_eq_sub_one] at ht
  omega

end PolynomialVFT.Conditional
