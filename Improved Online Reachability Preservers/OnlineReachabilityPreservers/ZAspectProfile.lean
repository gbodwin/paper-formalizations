import OnlineReachabilityPreservers.WindowScaleLinear

/-! Logarithmic comparison when there are more vertices than paths.
Keep the budgets in their original roles in the three-quarter estimate.
The two lower constructions exchange dominance at y = (4/3 - 2δ)x. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Aspect
noncomputable section
variable {k : ℕ} {x y : ℝ}

def profile (k : ℕ) (x y : ℝ) : ℝ :=
  max 0 (max (3/4*x+1/2*y) (5983/10000*x+14017/20000*y) -
    max x (max (2/3*x+1/2*y) (Band.slope k*x+y)))

def vertex (k : ℕ) : ℝ :=
  if k = 4 then 11881/120000 else if k = 5 then 2233/18750 else 7949/60000

def path (k : ℕ) : ℝ :=
  if k = 4 then 1/8 else if k = 5 then 319/2500 else 7949/60000

theorem powers (four : 4 ≤ k) :
    Band.exponent k ≤ path k ∧ path k < 5/37 ∧ vertex k ≤ Band.exponent k := by
  rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl|rfl|h
  · norm_num [path,vertex,Band.values.1]
  · norm_num [path,vertex,Band.values.2.1]
  norm_num [path,vertex,Band.values.2.2 k h,show k ≠ 4 by omega,show k ≠ 5 by omega]

theorem bounds (four : 4 ≤ k) (hy : 0 ≤ y) (le : y ≤ x) :
    profile k x y ≤ min (vertex k*x) (path k*y) := by
  have aux {d u v : ℝ} (a : 1/12 ≤ u) (b : 1/8 ≤ v)
      (c : -2051/30000 + 4017/20000*(4/3-2*d) ≤ u)
      (e : -2051/30000 + 4017/20000*(4/3-2*d) ≤ v*(4/3-2*d))
      (lo : 0 ≤ 5983/10000-d) (hi : 0 < 4/3-2*d) :
      max 0 (max (3/4*x+1/2*y) (5983/10000*x+14017/20000*y) -
        max x (max (2/3*x+1/2*y) (d*x+y))) ≤ min (u*x) (v*y) := by
    let z := max x (max (2/3*x+1/2*y) (d*x+y))
    have X := hy.trans le
    have zx : x ≤ z := le_max_left ..
    have zl : 2/3*x+1/2*y ≤ z := (le_max_left ..).trans (le_max_right ..)
    have zd : d*x+y ≤ z := (le_max_right ..).trans (le_max_right ..)
    have ax := mul_le_mul_of_nonneg_right a X
    have by' := mul_le_mul_of_nonneg_right b hy
    refine max_le (le_min (by linarith) (by linarith)) ?_
    rw [sub_le_iff_le_add, ← min_add_add_right]
    refine max_le (le_min (by linarith only [zl,ax]) (by linarith only [zx,zl,by'])) (le_min ?_ ?_)
    · linarith only [zl,zd,mul_le_mul_of_nonneg_right c X]
    apply le_of_mul_le_mul_left _ hi
    linarith only [mul_le_mul_of_nonneg_right e hy, mul_le_mul_of_nonneg_left zl lo,zd]
  unfold profile
  rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl|rfl|h
  · apply aux <;> norm_num [vertex,path,Band.slope]
  · apply aux <;> norm_num [vertex,path,Band.slope]
  apply aux <;> norm_num [vertex,path,Band.slope,show min k 6 = 6 by omega,show k ≠ 4 by omega,show k ≠ 5 by omega]

end
end OnlineReachabilityPreservers.Comparison.Aspect
