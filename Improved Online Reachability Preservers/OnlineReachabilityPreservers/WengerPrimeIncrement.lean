import OnlineReachabilityPreservers.WengerPrimeWeights

/-! A uniform lower bound on the increment of the log factorial quotient.
Each numerator factor is bounded below at the left endpoint, and each
denominator factor is bounded above at the right endpoint. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.WengerPrime

open Real

private theorem block {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    let delta := log ((a*(m+1)).factorial : ℝ) - log ((a*m).factorial : ℝ)
    a * (log a + log m) ≤ delta ∧ delta ≤ a * (log a + log ((m:ℝ)+1)) := by
  have start : 0 < a*m := Nat.mul_pos ha hm
  have aux (j : ℕ) (hj : j ≤ a) :
      let change := log ((a*m+j).factorial : ℝ) - log ((a*m).factorial : ℝ)
      j * (log a + log m) ≤ change ∧ change ≤ j * (log a + log ((m:ℝ)+1)) := by
    dsimp only
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨lo,hi⟩ := ih (by omega)
      have lower : log (a:ℝ) + log m ≤ log (↑(a*m+j+1 : ℕ)) := by
        rw [← log_mul (by positivity) (by positivity)]
        exact log_le_log (by positivity) (by exact_mod_cast (show a*m ≤ a*m+j+1 by omega))
      have upper : log (↑(a*m+j+1 : ℕ)) ≤ log (a:ℝ) + log ((m:ℝ)+1) := by
        rw [← log_mul (by positivity) (by positivity)]
        apply log_le_log (by positivity)
        exact_mod_cast (show a*m+j+1 ≤ a*(m+1) by rw [Nat.mul_add, Nat.mul_one]; omega)
      rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
        log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), Nat.cast_succ j]
      constructor <;> linarith only [lo,hi,lower,upper]
  simpa only [Nat.mul_add, Nat.mul_one] using aux a le_rfl

private theorem numeric :
    39 * log 2 + 15 * log 15 + 10 * log 10 + 6 * log 6 + 31 * log 101 ≤
    30 * log 30 + 31 * log 100 := by
  have h : (2:ℝ)^39 * 15^15 * 10^10 * 6^6 * 101^31 ≤ 30^30 * 100^31 := by norm_num
  have t := log_le_log (by positivity) h
  simp (disch := positivity) only [log_mul, log_pow] at t
  exact_mod_cast t

/-- The quotient grows by at least a factor of 2^39 at each step from 100 on. -/
theorem logQuotient_step {m : ℕ} (large : 100 ≤ m) :
    39 * log 2 ≤ logQuotient (m+1) - logQuotient m := by
  have pos : 0 < m := by omega
  have ratio : log 100 + log ((m:ℝ)+1) ≤ log 101 + log m := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    linarith only [show (100:ℝ) ≤ m by exact_mod_cast large]
  have n₁ := (block (a := 30) (by decide) pos).1
  have n₂ := (block (a := 1) (by decide) pos).1
  have d₁ := (block (a := 15) (by decide) pos).2
  have d₂ := (block (a := 10) (by decide) pos).2
  have d₃ := (block (a := 6) (by decide) pos).2
  simp only [one_mul, Nat.cast_one, log_one, zero_add] at n₂
  push_cast at n₁ d₁ d₂ d₃
  unfold logQuotient
  linarith only [ratio, numeric, n₁,n₂,d₁,d₂,d₃]

theorem logQuotient_growth {m : ℕ} (large : 100 ≤ m) (k : ℕ) :
    (k:ℝ) * (39 * log 2) ≤ logQuotient (m+k) - logQuotient m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, logQuotient_step (m := m+k) (by omega)]

end OnlineReachabilityPreservers.WengerPrime
