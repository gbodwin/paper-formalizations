import PublicGoods.Cooperative
import PublicGoods.Jet
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {a : Vec ι} (E : Economy ι)
def du (a v : Vec ι) (i : ι) : ℝ :=
  -derivWithin (fun t : ℝ => -E.u (a + t • v) i) (Ioi 0) 0

theorem du_limit (ha : Inside a) (v : Vec ι) (i : ι) :
    Tendsto (fun t : ℝ => (E.u (a+t • v) i - E.u a i)/t) (𝓝[>] 0) (𝓝 (E.du a v i)) := by
  let S := {t : ℝ | a + t • v ∈ Box}
  have h0 : (0:ℝ) ∈ interior S := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, a j + t * v j ∈ Ioo (0:ℝ) 1 := by
      apply eventually_all.mpr
      intro j
      have c : Continuous (fun t : ℝ => a j + t * v j) :=
        continuous_const.add (continuous_id'.mul continuous_const)
      exact c.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds (by simpa using ha j))
    exact mem_interior_iff_mem_nhds.mpr (h.mono fun _ ht =>
      ⟨fun j => (ht j).1.le,fun j => (ht j).2.le⟩)
  have mix (x y r s : ℝ) (he : r+s = 1) :
      a + (r • x + s • y) • v = r • (a + x • v) + s • (a + y • v) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul,
      add_smul,smul_assoc,smul_assoc]
  have hc : ConcaveOn ℝ S (fun t : ℝ => E.u (a+t • v) i) := by
    constructor
    · intro x hx y hy r s hr hs he
      change a + _ • v ∈ Box
      rw [mix x y r s he]
      exact (E.conc i).1 hx hy hr hs he
    intro x hx y hy r s hr hs he
    dsimp only
    rw [mix x y r s he]
    exact (E.conc i).2 hx hy hr hs he
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hc.neg.hasDerivWithinAt_rightDeriv_of_mem_interior h0)
  unfold du
  refine ht.neg.congr' (Eventually.of_forall fun t => ?_)
  simp [slope_def_field,← neg_div]
  ring

theorem du_zero (ha : Inside a) : E.du a 0 = 0 := by
  ext i
  apply tendsto_nhds_unique (E.du_limit ha 0 i)
  simp

theorem du_scale (ha : Inside a) (v : Vec ι) {r : ℝ} (hr : 0 < r) (i : ι) :
    E.du a (r • v) i = r * E.du a v i := by
  have hc : Tendsto (fun t : ℝ => t*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have c : Continuous (fun t : ℝ => t*r) := continuous_id'.mul continuous_const
      simpa using c.continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ht hr
  apply tendsto_nhds_unique (E.du_limit ha (r • v) i)
  refine (((E.du_limit ha v i).comp hc).const_mul r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply,smul_smul]
  field_simp

theorem du_concave (ha : Inside a) (i : ι) : ConcaveOn ℝ univ (fun v => E.du a v i) := by
  refine ⟨convex_univ,?_⟩
  intro v _ w _ r s hr hs he
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (((E.du_limit ha v i).const_mul r).add
    ((E.du_limit ha w i).const_mul s)) (E.du_limit ha (r • v+s • w) i)
  filter_upwards [ha.eventually v,ha.eventually w,self_mem_nhdsWithin] with t ht hu hp
  have hp' : 0 < t := hp
  have hm : a+t • (r • v+s • w) = r • (a+t • v) + s • (a+t • w) := by
    rw [smul_add r,smul_add s,add_add_add_comm,← add_smul,he,one_smul,
      smul_add,smul_comm t r,smul_comm t s]
  have hh := (E.conc i).2 ht hu hr hs he
  simp only [smul_eq_mul] at hh
  rw [hm,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply (div_le_div_iff_of_pos_right hp').mpr
  linarith [congrArg (fun z => z * E.u a i) he]

theorem du_cont (ha : Inside a) : Continuous (E.du a) :=
  continuous_pi fun i => continuousOn_univ.mp ((E.du_concave ha i).continuousOn isOpen_univ)

theorem du_add (ha : Inside a) (v w : Vec ι) (i : ι) :
    E.du a v i + E.du a w i ≤ E.du a (v+w) i := by
  have h := (E.du_concave ha i).2 (mem_univ v) (mem_univ w)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  dsimp only at h
  rw [← smul_add (1/2 : ℝ) v w,E.du_scale ha _ (by norm_num : (0:ℝ) < 1/2)] at h
  simp only [smul_eq_mul] at h
  linarith

theorem du_upper (ha : Inside a) {x : Vec ι} (hx : x ∈ Box) (i : ι) :
    E.u x i - E.u a i ≤ E.du a (x-a) i := by
  apply ge_of_tendsto (E.du_limit ha (x-a) i)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
  have hp : 0 < t := ht
  have hq : t < 1 := ht'
  have he : a + t • (x-a) = (1-t) • a + t • x := by ext j; simp; ring
  rw [he]
  apply (le_div_iff₀ hp).mpr
  have hc := (E.conc i).2 ha.box hx (sub_nonneg.mpr hq.le) hp.le (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hc
  linarith

theorem du_coop (ha : Inside a) : Cooperative (E.du a) := by
  refine ⟨E.du_zero ha,E.du_cont ha,?_⟩
  intro x y hxy i hi
  let v := y-x
  obtain ⟨r,hb,hr⟩ := ((ha.eventually v).and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hr' : 0 < r := hr
  have hv : 0 < v := sub_pos.mpr hxy
  have hu := E.ext ha.box hb (lt_add_of_pos_right _ (smul_pos hr' hv)) i
    (by simp [v,hi])
  have hj := E.du_upper ha hb i
  rw [add_sub_cancel_left,E.du_scale ha _ hr'] at hj
  have hpos := pos_of_mul_pos_right ((sub_pos.mpr hu).trans_le hj) hr'.le
  have hadd := E.du_add ha v x i
  rw [show v+x = y from sub_add_cancel _ _] at hadd
  linarith
end PublicGoods.Economy
