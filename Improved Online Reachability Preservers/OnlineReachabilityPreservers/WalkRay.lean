import OnlineReachabilityPreservers.WalkRates

/-! Rounded geometric budgets give concrete sequences with the
prescribed growth rates. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetWalk
open Real
variable {x : ℝ}

noncomputable def ray (x : ℝ) (i : ℕ) := ⌈(2:ℝ)^(x*i)⌉₊

theorem ray_schedule (hx : x ≤ 1) : Schedule (ray x) := by
  refine ⟨by simp [ray],fun i => Nat.ceil_pos.mpr (by positivity),?_⟩
  intro i
  apply Nat.ceil_le.mpr
  push_cast
  calc
    _ = (2:ℝ)^x * (2:ℝ)^(x*i) := by
      rw [mul_add,mul_one,add_comm,rpow_add (by norm_num)]
    _ ≤ 2 * (ray x i:ℝ) := by
      apply mul_le_mul _ (Nat.le_ceil _) (by positivity) (by norm_num)
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) hx

theorem ray_one (i : ℕ) : ray 1 i = 2^i := by
  simp only [ray,one_mul,rpow_natCast]
  rw [show (2:ℝ)^i = ((2^i:ℕ):ℝ) by norm_cast,Nat.ceil_natCast]

def reduce (u : ℕ → ℕ) (i : ℕ) := (u i+3)/4

theorem Schedule.reduce_ok {u : ℕ → ℕ} (a : Schedule u) : Schedule (reduce u) := by
  refine ⟨by simp [reduce,a.start],?_,?_⟩
  · intro i
    have := a.pos i
    unfold reduce
    omega
  intro i
  have := a.step i
  unfold reduce
  omega

theorem room {u : ℕ → ℕ} {i : ℕ} (big : 2 ≤ u i) :
    2*reduce u i ≤ u i ∧ u i ≤ 4*reduce u i := by
  unfold reduce
  omega

theorem big (hx : 0 < x) (i : ℕ) : 2 ≤ ray x (i+1) := by
  have h : (1:ℝ) < (2:ℝ)^(x*((i+1:ℕ):ℝ)) :=
    one_lt_rpow (by norm_num) (by positivity)
  have l := h.trans_le (Nat.le_ceil _)
  exact_mod_cast l

theorem ray_reaches (x : ℝ) (t : ℕ) : Reaches (reduce (ray x)) t x := by
  have high : ray x t ≤ 4*reduce (ray x) t := by unfold reduce; omega
  have vx : (2:ℝ)^(x*t) ≤ 4*(reduce (ray x) t:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast high)
  have pos : 0 < (reduce (ray x) t:ℝ) := by
    have := (show 0 < (2:ℝ)^(x*t) by positivity).trans_le vx
    linarith
  have est := log_le_log (by positivity) vx
  rw [log_rpow (by norm_num),log_mul (by norm_num) pos.ne',
    show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat] at est
  unfold Reaches
  linarith

end OnlineReachabilityPreservers.BudgetWalk
