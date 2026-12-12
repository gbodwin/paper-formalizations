import OnlineReachabilityPreservers.WengerPrimeIncrement

/-! An effective short interval for choosing a Wenger field. All endpoints
are integer multiples, so the only rounding is in the choice of interval. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.WengerPrime

open Real Chebyshev Finset

private theorem error {x : ℝ} (hx : 10000000000 ≤ x) :
    ψ x - θ x ≤ x / 1024 := by
  have pos : 0 < x := by linarith
  have big : 100000 ≤ √x := (le_sqrt (by norm_num) pos.le).mpr (by linarith)
  have bound := log_le_sub_one_of_pos (show 0 < √x / 2^16 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_sqrt pos.le] at bound
  have small := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  push_cast at bound
  have aux : 2 * log x ≤ √x / 1024 := by linarith only [small, big, bound]
  calc
    _ ≤ 2 * √x * log x := psi_sub_theta_le (by linarith)
    _ = √x * (2 * log x) := by ring
    _ ≤ √x * (√x / 1024) := mul_le_mul_of_nonneg_left aux (sqrt_nonneg _)
    _ = _ := by rw [← mul_div_assoc, ← pow_two, sq_sqrt pos.le]

private theorem theta_rise {t : ℕ} (large : 40000000 ≤ t) :
    θ (↑(1500*t : ℕ)) < θ (↑(1890*t : ℕ)) := by
  have h₁ := (logQuotient_bounds (50*t)).1
  have h₂ := (logQuotient_bounds (63*t)).2
  have growth := logQuotient_growth (m := 50*t) (by omega) (13*t)
  rw [show 50*t + 13*t = 63*t by omega] at growth
  have e₁ := error (x := ↑(250*t : ℕ)) (by exact_mod_cast (show 10000000000 ≤ 250*t by omega))
  have e₂ := error (x := ↑(1890*t : ℕ)) (by exact_mod_cast (show 10000000000 ≤ 1890*t by omega))
  have upper := theta_le_log4_mul_x (x := ↑(250*t : ℕ)) (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at upper
  have lower := theta_le_psi ↑(1500*t : ℕ)
  have lt := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at lt
  have c : 1/2 ≤ log 2 := by linarith only [lt]
  have tPos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have cost := mul_le_mul_of_nonneg_right c tPos.le
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h₁
  rw [← Nat.mul_assoc] at h₂
  change ψ (↑(1500*t : ℕ)) ≤ logQuotient (50*t) + ψ (↑(250*t : ℕ)) at h₁
  change logQuotient (63*t) ≤ ψ (↑(1890*t : ℕ)) at h₂
  push_cast at growth upper e₁ e₂ h₁ h₂ lower ⊢
  linarith only [tPos, cost, upper, growth, e₁, e₂, h₁, h₂, lower]

/-- There is a prime strictly above 1500t and at most 1890t for t ≥ 40000000. -/
theorem prime_in_interval {t : ℕ} (large : 40000000 ≤ t) :
    ∃ q : ℕ, q.Prime ∧ 1500*t < q ∧ q ≤ 1890*t := by
  have rise := theta_rise large
  simp only [theta, Nat.floor_natCast] at rise
  by_contra! none
  have eq : (Ioc 0 (1890*t)).filter Nat.Prime = (Ioc 0 (1500*t)).filter Nat.Prime := by
    ext q
    simp only [mem_filter, mem_Ioc]
    by_cases h : q.Prime
    · have := none q h
      simp only [h, and_true]
      omega
    · simp [h]
  rw [eq] at rise
  exact (lt_irrefl _ rise)

/-- Select a prime field in a sixth-power window adapted to the product P
of the two budgets. The extra slack absorbs rounding to a multiple of 1500. -/
theorem prime_in_sixth_window {P : ℕ} (large : 60000000000^6 ≤ P) :
    ∃ q : ℕ, q.Prime ∧ 60000000000 ≤ q ∧ 12*P ≤ 5*q^6 ∧ 4*q^6 ≤ 39*P := by
  have pos : 0 < P := (show 0 < 60000000000^6 by decide).trans_le large
  have existsScale : ∃ m : ℕ, 12*P ≤ 5*(1500*m)^6 := by
    refine ⟨P, ?_⟩
    have h := Nat.le_self_pow (show 6 ≠ 0 by decide) (1500*P)
    omega
  let t := Nat.find existsScale
  have lo : 12*P ≤ 5*(1500*t)^6 := Nat.find_spec existsScale
  have big : 40000000 < t := by
    by_contra! le
    have bound := Nat.pow_le_pow_left (show 1500*t ≤ 60000000000 by omega) 6
    omega
  have prev : 5*(1500*(t-1))^6 < 12*P :=
    lt_of_not_ge (Nat.find_min existsScale (m := t-1) (show t-1 < t by omega))
  obtain ⟨q,prime,lower,upper⟩ := prime_in_interval big.le
  have cmp : 1000*q ≤ 1261*(1500*(t-1)) := by omega
  refine ⟨q,prime,by omega,lo.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower.le _)),?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 5*1000^6) _ (by decide)
  calc
    _ = 20*(1000*q)^6 := by ring
    _ ≤ 20*(1261*(1500*(t-1)))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp _)
    _ = (4*1261^6)*(5*(1500*(t-1))^6) := by ring
    _ ≤ (4*1261^6)*(12*P) := Nat.mul_le_mul_left _ prev.le
    _ = (4*1261^6*12)*P := by ring
    _ ≤ (5*1000^6*39)*P := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

end OnlineReachabilityPreservers.WengerPrime
