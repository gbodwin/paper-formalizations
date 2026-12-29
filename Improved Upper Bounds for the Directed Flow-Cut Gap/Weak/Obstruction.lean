import Directed.MakeLog
namespace Directed.LDD
open Maker

/-- On x = 1/m, even an eventual constant lower bound c/x fails for log₂(1+1/x). -/
theorem log_obstruction (c : ℝ) (hc : 0 < c) (M : ℕ) :
    ∃ m : ℕ, M < m ∧ logTwo (1+m) < c * (m:ℝ) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (3/c)
  let k := t + M + 1
  have u : 3 < (k:ℝ)*c := (div_lt_iff₀ hc).mp (ht.trans_le (by exact_mod_cast (by omega : t ≤ k)))
  have v : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have a : k < 2^k := Nat.lt_two_pow_self
  have b : k^2 ≤ 2^(k*2) := (Nat.pow_le_pow_left a.le 2).trans_eq (pow_mul ..).symm
  refine ⟨2^(k*2),lt_of_lt_of_le (by nlinarith [show M < k by omega]) b,?_⟩
  have e : 1 + 2^(k*2) ≤ (2:ℕ)^(k*2+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^(k*2) := by positivity
    omega
  have l : logTwo (1+2^(k*2)) ≤ ((k*2+1:ℕ):ℝ)/1 :=
    Real.sSup_le (by simpa using (upper (q:=1) (p:=k*2+1)
      (n:=1+2^(k*2)) (by decide) (by simpa using e))) (by positivity)
  apply l.trans_lt
  push_cast
  have p : (k:ℝ)^2 ≤ 2^(k*2) := by exact_mod_cast b
  linarith [mul_le_mul_of_nonneg_left p hc.le,mul_lt_mul_of_pos_left u (show (0:ℝ) < k by linarith)]

/-- Concrete family for the excessive cost of the exact historical log comparison. -/
theorem operand (k : ℕ) :
    (2:ℕ)^(2^k) ≤ 3^(2^k) ∧ ((2:ℕ)^(2^k)).log2 = 2^k := by
  refine ⟨Nat.pow_le_pow_left (by decide) _,?_⟩
  have h : (2:ℕ)^(2^k) ≠ 0 := by positivity
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt h).mpr
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))) (le_of_not_gt fun e =>
      (lt_irrefl _ ((Nat.log2_lt h).mp e)))
end Directed.LDD
