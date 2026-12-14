import OnlineReachabilityPreservers.WindowScaleMoment

/-! One symmetric upper rate for Theorem 38, and interpolation
of the two lower rates on the logarithmic scale. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Band
open Finset Filter Topology

/-- Fix the iteration once, independently of the cutoff and budgets. -/
theorem iteration :
    ∃ j : ℕ, 27/37 ≤ onlineFirstExponent j ∧ onlineFirstExponent j ≤ 1 ∧
      14017/20000 ≤ onlineSecondExponent j ∧ onlineSecondExponent j ≤ 1 := by
  have lo : 0 < onlineCubic (14017/20000) := by norm_num [onlineCubic]
  have hi : onlineCubic (701/1000) < 0 := by norm_num [onlineCubic]
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc' (by norm_num : (14017:ℝ)/20000 ≤ 701/1000)
    (show Continuous onlineCubic by unfold onlineCubic; fun_prop).continuousOn
    (show 0 ∈ Set.Icc (onlineCubic (701/1000)) (onlineCubic (14017/20000)) from ⟨hi.le,lo.le⟩)
  have ht : 14017/20000 < a := ha.1.lt_of_ne fun e => lo.ne' (e ▸ hz)
  have hu : a < 701/1000 := ha.2.lt_of_ne fun e => hi.ne (e ▸ hz)
  have hf : 27/37 < (2+a)/(3+a) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨_,bs,as',bl,al⟩ := theorem38_exponent_limits (α := a) ⟨by linarith,hu⟩ hz
  obtain ⟨j,hj,hj'⟩ := ((al.eventually (Ioi_mem_nhds hf)).and (bl.eventually (Ioi_mem_nhds ht))).exists
  exact ⟨j,le_of_lt hj,(as' j).2.le.trans (by norm_num),le_of_lt hj',(bs j).2.le.trans (by linarith)⟩

/-- Move the larger budget to the exponent at least two thirds. -/
theorem sorted {a x y : ℝ} (lo : 14017/20000 ≤ a) (hi : a ≤ 1) :
    a*x+(2-2*a)*y ≤ max (max x y) (14017/20000*max x y+5983/10000*min x y) := by
  have bound {u v : ℝ} :
      a*u+(2-2*a)*v ≤ max u (14017/20000*u+5983/10000*v) := by
    rcases le_total u (2*v) with h|h
    · exact le_max_of_le_right (by
        linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h)])
    exact le_max_of_le_left (by
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h)])
  rcases le_total y x with h|h
  · rw [max_eq_left h,min_eq_right h]
    exact bound
  rw [max_eq_right h,min_eq_left h]
  apply le_trans _ (bound (u:=y) (v:=x))
  linarith only [mul_nonneg (show 0 ≤ 3*a-2 by linarith) (sub_nonneg.mpr h)]

noncomputable def slope (k : ℕ) : ℝ := 1/((min k 6 : ℕ):ℝ)

noncomputable def exponent (k : ℕ) : ℝ := 661/4000 - 983/5000*slope k

theorem values :
    exponent 4 = 1161/10000 ∧ exponent 5 = 12593/100000 ∧
    ∀ k, 6 ≤ k → exponent k = 7949/60000 := by
  refine ⟨by norm_num [exponent,slope],by norm_num [exponent,slope],?_⟩
  intro k big
  norm_num [exponent,slope,min_eq_right big]

theorem range {k : ℕ} (four : 4 ≤ k) :
    slope k ≤ 1/4 ∧ 0 ≤ exponent k := by
  have lb : (4:ℝ) ≤ ((min k 6 : ℕ):ℝ) := by exact_mod_cast (show 4 ≤ min k 6 by omega)
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) lb
  exact ⟨h,by unfold exponent; change slope k ≤ _ at h; linarith⟩

/-- Weight 983/5000 on the moment lower bound and 4017/5000
on the lattice bound matches the coefficient of the smaller budget. -/
theorem interpolate {k : ℕ} {X Y Z : ℝ}
    (lattice : 2/3*X+1/2*Y ≤ Z) (field : slope k * X + Y ≤ Z) :
    14017/20000*X+5983/10000*Y ≤
      min (exponent k * X) ((5983/20000-slope k)*X+4017/10000*(X-Y)) + Z := by
  rw [← min_add_add_right]
  unfold exponent
  apply le_min <;> linarith

end OnlineReachabilityPreservers.Comparison.Band
