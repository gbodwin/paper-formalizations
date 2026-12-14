import OnlineReachabilityPreservers.ThirdBudgetComparison
import OnlineReachabilityPreservers.ComparisonCriterion

/-! Thin a balanced prime moment system from above the larger budget.
The two restrictions need not have comparable densities. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Band
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k B : ℕ}

theorem moment (hn : 0 < n) (hp : 0 < p) (two : 2 ≤ k)
    (full : FullMaximum n p k B) :
    (max n p : ℕ) * (min n p)^k ≤ (2^(k+1)*B)^k := by
  obtain ⟨q,prime,lo,hi⟩ := prime_above_root (by omega : 0 < k) (hn.trans_le (le_max_left n p))
  let : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨rows,_,nd,ok,total,_⟩ := prime_moment_full_rows q k two
  let b := min n p
  have pb : 0 < b := lt_min hn hp
  have fit : b ≤ q^k := min_le_max.trans lo
  let l := q^k/b+1
  have cover : q^k ≤ l*b := ((Nat.div_lt_iff_lt_mul pb).mp (Nat.lt_succ_self _)).le
  have bound : q^(k+1) ≤ 2^k*l*B := by
    rw [← total]
    rcases le_total n p with h|h
    · rw [max_eq_right h] at hi
      exact scaled_rectangle_mass_bound (half := false) (k := k)
        (Nat.succ_pos _) (by positivity) full.2
        (cover.trans (Nat.mul_le_mul_left _ (min_le_left ..))) hi rows
        (fun i => (nd i).2.1) (ok k (min_le_left ..))
    rw [max_eq_left h] at hi
    rw [mul_comm (2^k)]
    exact scaled_rectangle_mass_bound (half := false) (k := k)
      (by positivity) (Nat.succ_pos _) full.2 hi
      (cover.trans (Nat.mul_le_mul_left _ (min_le_right ..))) rows
      (fun i => (nd i).2.1) (ok k (min_le_left ..))
  have stripe : l*b ≤ 2*q^k := by
    unfold l
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (q^k) b
    omega
  have low : q*b ≤ 2^(k+1)*B := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos prime.pos k)
    calc
      _ = q^(k+1)*b := by rw [pow_succ,mul_assoc]
      _ ≤ (2^k*l*B)*b := Nat.mul_le_mul_right _ bound
      _ = 2^k*(l*b)*B := by ring
      _ ≤ 2^k*(2*q^k)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ stripe)
      _ = _ := by rw [pow_succ]; ring
  exact (Nat.mul_le_mul_right (b^k) lo).trans ((mul_pow q b k).symm.le.trans
    (Nat.pow_le_pow_left low _))

theorem moment_rate (hn : 0 < n) (hp : 0 < p) (four : 4 ≤ k) (small : k ≤ 5)
    (full : FullMaximum n p k B) :
    (max (n:ℝ) p)^(1/(k:ℝ)) * min (n:ℝ) p ≤ 7077888*(B:ℝ) := by
  have pos : 0 < k := by omega
  have kp : 0 < (k:ℝ) := by exact_mod_cast pos
  have fit := moment hn hp (by omega) full
  apply le_of_pow_le_pow_left₀ pos.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ max (n:ℝ) p),
    one_div_mul_cancel kp.ne',Real.rpow_one]
  have coef : 2^(k+1) ≤ 7077888 := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : k+1 ≤ 6)).trans (by decide)
  exact_mod_cast fit.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right B coef) k)

end OnlineReachabilityPreservers.Comparison.Band
