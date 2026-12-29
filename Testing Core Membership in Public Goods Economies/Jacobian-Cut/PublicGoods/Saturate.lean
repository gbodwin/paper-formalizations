import PublicGoods.Counterexamples
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods
variable {d : ℝ}

def sat (d t : ℝ) := if t ≤ 0 then t else d*t/(d+t)
@[simp] theorem sat_zero (d : ℝ) : sat d 0 = 0 := by simp [sat]

theorem sat_lt (hd : 0 < d) (t : ℝ) : sat d t < d := by
  unfold sat
  split
  · linarith
  · apply (div_lt_iff₀ (by linarith : 0 < d+t)).mpr
    nlinarith [sq_pos_of_pos hd]

theorem sat_mono (hd : 0 < d) : StrictMono (sat d) := by
  intro x y h
  by_cases hx : x ≤ 0
  · by_cases hy : y ≤ 0
    · simpa [sat,hx,hy] using h
    simp only [sat,ite_eq_left hx,ite_eq_right hy]
    have : 0 < y := lt_of_not_ge hy
    exact hx.trans_lt (by positivity)
  have hx' := lt_of_not_ge hx
  have hy := hx'.trans h
  simp only [sat,ite_eq_right hx,ite_eq_right hy.not_ge]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (sq_pos_of_pos hd) (sub_pos.mpr h)]

theorem sat_support (hd : 0 < d) (x : ℝ) :
    ∃ m : ℝ, ∀ y, sat d y ≤ sat d x + m * (y - x) := by
  by_cases hx : x ≤ 0
  · refine ⟨1,fun y => ?_⟩
    simp only [sat,ite_eq_left hx]
    split
    · linarith
    · apply (div_le_iff₀ (by linarith : 0 < d+y)).mpr; nlinarith [sq_nonneg y]
  have hx' := lt_of_not_ge hx
  refine ⟨d^2/(d+x)^2,fun y => ?_⟩
  simp only [sat,ite_eq_right hx]
  split
  · rename_i hy
    field_simp
    linarith [mul_nonneg hd.le (sq_nonneg x),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le hx'.le) hy,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hy]
  · rename_i hy
    have hy' := lt_of_not_ge hy
    field_simp
    linarith [mul_nonneg hd.le (sq_nonneg (x-y))]

theorem sat_concave (hd : 0 < d) : ConcaveOn ℝ univ (sat d) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul]
  let z := a*x+b*y
  obtain ⟨m,hm⟩ := sat_support hd z
  have hz : a * (sat d z + m * (x - z)) + b * (sat d z + m * (y - z)) = sat d z := by
    calc
      _ = (a+b)*sat d z + m*((a*x+b*y) - (a+b)*z) := by ring
      _ = _ := by simp [he,z]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hm x) ha)
    (mul_le_mul_of_nonneg_left (hm y) hb)).trans hz.le

theorem sat_deriv (hd : 0 < d) : HasDerivAt (sat d) 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,sat_zero,sub_zero,smul_eq_mul]
  have h : Tendsto (fun t : ℝ => d/(d+t)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => d/(d+t)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hd.ne')
    simpa [hd.ne'] using hc.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  refine Tendsto.congr' ?_ (Tendsto.if (p := fun t : ℝ => t ≤ 0)
    (tendsto_const_nhds (x := (1:ℝ))) (h.mono_left inf_le_left))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  by_cases hl : t ≤ 0
  · simp [hl,sat,hn]
  simp only [sat,ite_eq_right hl]
  field_simp

theorem sat_diff (hd : 0 < d) : Differentiable ℝ (sat d) := by
  intro x
  rcases lt_trichotomy x 0 with h|rfl|h
  · apply (differentiableAt_id (𝕜 := ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [sat,(show y < 0 from hy).le]
  · exact (sat_deriv hd).differentiableAt
  · have hq : DifferentiableAt ℝ (fun t : ℝ => d*t/(d+t)) x :=
      (differentiableAt_const _ |>.mul differentiableAt_id).div
        ((differentiableAt_const _).add differentiableAt_id) (by change d+x ≠ 0; positivity)
    apply hq.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [sat,(show 0 < y from hy).not_ge]

end PublicGoods
