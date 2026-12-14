import OnlineReachabilityPreservers.WalkGrowth
import OnlineReachabilityPreservers.DimensionCurve

/-! If a step fails, the logarithmic contribution beyond doubling is
at most one s-th of a bit. Successful steps cost at most one extra bit. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
open Real
variable {M B s t : ℕ}

theorem slow (ps : 0 < s) (pm : 0 < M) (pb : 0 < B)
    (small : 4*s*M ≤ (4*s+2)*2*B) :
    log M ≤ log B + (1+1/(s:ℝ))*log 2 := by
  have x : 0 < (s:ℝ) := by exact_mod_cast ps
  have b : 0 < (B:ℝ) := by exact_mod_cast pb
  have m : 0 < (M:ℝ) := by exact_mod_cast pm
  have h : 4*(s:ℝ)*M ≤ (4*s+2)*2*B := by exact_mod_cast small
  have one : (1:ℝ)/2 ≤ log 2 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at this
    linarith
  have r : (M:ℝ)/(2*B)-1 ≤ 1/s*log 2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right one b.le]
  have est := (log_le_sub_one_of_pos (show 0 < (M:ℝ)/(2*B) by positivity)).trans r
  rw [log_div m.ne' (by positivity),log_mul (by norm_num) b.ne'] at est
  linarith

theorem fast (pm : 0 < M) (pb : 0 < B) (high : M ≤ 2*2*B) :
    log M ≤ log B + 2*log 2 := by
  have cut : (M:ℝ) ≤ 2*2*B := by exact_mod_cast high
  have est := log_le_log (by positivity) cut
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by norm_num)] at est
  linarith

structure Schedule (u : ℕ → ℕ) : Prop where
  start : u 0 = 1
  pos : ∀ i, 0 < u i
  step : ∀ i, u (i+1) ≤ 2*u i

theorem Schedule.cap {u : ℕ → ℕ} (ok : Schedule u) (j : ℕ) : u j ≤ 2^j := by
  induction j with
  | zero => simp [ok.start]
  | succ i ih =>
    rw [pow_succ']
    exact (ok.step i).trans (Nat.mul_le_mul_left _ ih)

theorem linear (pm : 0 < M) (thin : M ≤ 8*2^t) :
    log M ≤ (3+(t:ℝ))*log 2 := by
  rw [show (8:ℕ)=2^3 by decide,← pow_add] at thin
  have est := log_le_log (by positivity : 0 < (M:ℝ))
    (show (M:ℝ) ≤ (2:ℝ)^(3+t) by exact_mod_cast thin)
  simpa only [log_pow,Nat.cast_add,Nat.cast_ofNat] using est

end OnlineReachabilityPreservers.BudgetWalk
