import LogOrder
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Filter Real Fintype
variable {k m n : ℕ}
theorem quantitative {y s : ℝ} (hn : 0<n) (hl : 2≤l)
    (hy : 1≤y) (sq : s^2=log n*y) (large : 30*buffer k*y≤s)
    (small : log (4*l+4:ℝ)≤y)
    {f : ℕ → ℝ} (hf : f (dist l 1 k)<((dist l 1 k+2*(2*l-1)^k:ℕ):ℝ)) :
    Hard n f ((n:ℝ)^exponent (k+1)*exp (-((27*buffer k^2+1)*s))) := by
  obtain ⟨h,m,mp,c,v,a⟩ := balanceLog hy sq large
  have hm : (4*l+4)^capacity h k≤m := by
    have u := (mul_le_mul_of_nonneg_left small
      (Nat.cast_nonneg (α:=ℝ) (capacity h k))).trans c
    rw [← Real.log_pow] at u
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp u
  have hv : m^Hierarchy.cost (h+6) k≤n := by
    rw [← Real.log_pow] at v
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp v
  have hq : (n:ℝ)^exponent (k+1)*exp (-((27*buffer k^2+1)*s)) ≤ (m:ℝ)^demand h k := by
    rw [← Real.log_pow] at a
    rw [Real.rpow_def_of_pos (by positivity),← exp_add]
    exact (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
  obtain ⟨X,V,cx,cv,q,w,j,b,u⟩ := uniqueFamily hl hm
  obtain ⟨i,_,_,B,_,rfl,split,_⟩ := w
  have : Nonempty V := card_pos_iff.mp (lt_of_lt_of_le
    (by rw [j];positivity) (card_le_of_injective _ i.injective))
  exact lower B split (b.trans hv) (hq.trans (by exact_mod_cast u)) hf

theorem logRoom (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*log (log n)≤log n := by
  have h := ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).const_mul_left A).bound
    (show (0:ℝ)<1 by norm_num)
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually h,t.eventually (eventually_ge_atTop 0)] with n m g
  change 0≤log n at g
  simp only [Function.comp_apply,rpow_one,one_mul,norm_of_nonneg g] at m
  exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])

end Tower
end
