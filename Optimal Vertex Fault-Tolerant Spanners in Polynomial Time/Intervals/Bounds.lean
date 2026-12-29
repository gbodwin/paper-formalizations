import Intervals.Estimates

noncomputable section
namespace PolynomialVFT.Interval
open Finset Real
open ArithmeticFunction hiding log

theorem crude (n : ℕ) : P n ≤ (n : ℝ)*n := by
  calc
    _ ≤ ∑ _d ∈ Ioc 0 n, (n : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact vonMangoldt_le_log.trans ((log_le_self (by positivity)).trans
        (Nat.cast_le.mpr (mem_Ioc.mp hd).2))
    _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

theorem bottom (n : ℕ) : 557*n*log 2 - 300000 ≤ 420*P n := by
  let m := n/420
  have h : (n : ℝ) ≤ 420*m + 420 := by
    exact_mod_cast (show n ≤ 420*m + 420 by unfold m; omega)
  linarith only [mono (show 420*m ≤ n by unfold m; omega),below (420*m),lo_estimate m,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ log 2),two_log.2]

theorem top (n : ℕ) : 420*P n ≤ 649*n*log 2 + 10^16 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1000000
    · have hn : (n:ℝ) ≤ 1000000 := by exact_mod_cast hs
      have hh := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ n) hn
      linarith only [crude n,hh,show (0:ℝ) ≤ 649*n*log 2 by positivity]
    let m := n/420+1
    have h : 420*(m:ℝ) ≤ n + 420 := by
      exact_mod_cast (show 420*m ≤ n + 420 by unfold m; omega)
    have h1 := mono (show n ≤ 420*m by unfold m; omega)
    have h2 := above (420*m)
    rw [show 420*m/6=70*m by omega] at h2
    have h3 := ih (70*m) (by unfold m; omega)
    push_cast at h3
    have hn : (1000000:ℝ) ≤ n := by exact_mod_cast le_of_not_ge hs
    linarith only [h1,h2,h3,hi_estimate m,
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ log 2),two_log.2,
      mul_le_mul_of_nonneg_left two_log.1 (Nat.cast_nonneg (α:=ℝ) n),hn]

end PolynomialVFT.Interval
