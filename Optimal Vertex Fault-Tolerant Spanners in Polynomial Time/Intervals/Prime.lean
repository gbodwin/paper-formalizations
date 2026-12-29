import Intervals.Bounds
import Intervals.Powers

noncomputable section
namespace PolynomialVFT.Interval
open Real

theorem negligible {n : ℕ} (hn : 2^72 ≤ n) :
    4096*n.sqrt*log n ≤ n := by
  let k := n.sqrt.sqrt
  have hk : 262144 ≤ k := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)
  have hk' : (262144:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : k^4 ≤ n := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' n.sqrt) 2).trans (Nat.sqrt_le' n)
  have h2 : n < (k+1)^4 := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' n.sqrt) 2)
  have hp : 0 < n := by omega
  have hl := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ) < n) (Nat.cast_le.mpr h2.le)
  rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one] at hl
  have h3 : (n.sqrt:ℝ) ≤ (k+1:ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n.sqrt).le
  have h4 : log n ≤ 8*(k:ℝ) := by
    push_cast at hl
    linarith only [hk',hl,log_le_self (by positivity : (0:ℝ) ≤ k+1)]
  have h5 : (n.sqrt:ℝ) ≤ 4*(k:ℝ)^2 := by
    nlinarith only [h3,mul_self_le_mul_self (by positivity : (0:ℝ) ≤ k+1)
      (by linarith only [hk'] : (k:ℝ)+1 ≤ 2*k)]
  have h6 : (k:ℝ)^4 ≤ n := by exact_mod_cast h1
  have hl' : 0 ≤ log n := log_nonneg (by exact_mod_cast hp)
  linarith only [h6,mul_le_mul h5 h4 hl' (by positivity),
    mul_le_mul_of_nonneg_right hk' (by positivity : (0:ℝ) ≤ (k:ℝ)^3),
    show (0:ℝ) ≤ (k:ℝ)^3 by positivity]

theorem interval {n : ℕ} (hn : 2^72 ≤ n) :
    ∃ p, Nat.Prime p ∧ 6*n < 7*p ∧ p ≤ n := by
  let m := 6*n/7
  by_contra! h
  have hh := powers (show m ≤ n by unfold m; omega) (by omega) (by
    intro p hp hpn hpr
    exact (h p hpr (by unfold m at hp; omega)).not_ge hpn)
  have hm : 7*(m:ℝ) ≤ 6*n := by
    exact_mod_cast (show 7*m ≤ 6*n by unfold m; omega)
  have hn' : (2:ℝ)^72 ≤ n := by exact_mod_cast hn
  linarith only [hn',bottom n,top m,hh,negligible hn,
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ log 2),
    mul_le_mul_of_nonneg_left two_log.1 (Nat.cast_nonneg (α:=ℝ) n)]

end PolynomialVFT.Interval
