import LogSize
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Real Filter
theorem rate211 (k : ℕ) {A : ℝ} (p : 1≤A) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 2≤l → (4*l+4:ℝ)≤(log n)^A →
      ∀ f : ℕ → ℝ, f (dist l 1 k)<((dist l 1 k+2*(2*l-1)^k:ℕ):ℝ) →
      Hard n f ((n:ℝ)^exponent (k+1)*
        exp (-((27*buffer k^2+1)*√A*√(log n * log (log n))))) := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [logRoom ((30*buffer k)^2*A),eventually_ge_atTop (1:ℕ),
    t.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp t).eventually (eventually_ge_atTop 1)] with n g hn a b
  change 1≤log n at a
  change 1≤log (log n) at b
  let y := A*log (log n)
  let s := √A*√(log n * log (log n))
  have hy : 1≤y := one_le_mul_of_one_le_of_one_le p b
  have sq : s^2=log n*y := by
    unfold s y;rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)];ring
  have large : 30*buffer k*y≤s := by
    have j : (30*buffer k)^2*y≤log n := by unfold y;rw [← mul_assoc];exact g
    have v := mul_le_mul_of_nonneg_right j (show 0≤y by positivity)
    have m : 0≤s := by unfold s;positivity
    nlinarith only [v,sq,m]
  intro l hl u f hf
  rw [mul_assoc (27*buffer k^2+1)]
  apply quantitative hn hl hy sq large _ hf
  apply le_trans (log_le_log (by positivity) u)
  rw [Real.log_rpow (by positivity)]

end Tower
end
