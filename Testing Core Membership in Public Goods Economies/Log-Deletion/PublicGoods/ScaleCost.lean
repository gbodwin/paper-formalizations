import PublicGoods.Tester
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Scale
variable {ι : Type} [Fintype ι] {x b : Vec ι} {E : Economy ι}
def trial (x : Vec ι) (p : ι × ι) (r : ℝ) : Vec ι :=
  fun k => if k = p.2 then 0 else if k = p.1 then x k*(1-r) else x k
def cost (E : Economy ι) (x : Vec ι) (p : ι × ι) (r : ℝ) : ℝ :=
  if p.1 = p.2 then 1 else r + max 0 (E.u x p.1-E.u (trial x p r) p.1)

omit [Fintype ι] in
theorem trial_le (p : ι × ι) (hx : x ∈ Box) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    trial x p r ∈ Icc 0 x := by
  constructor <;> intro k <;> have h : 0 ≤ x k := hx.1 k <;> simp only [trial,Pi.zero_apply] <;>
    split_ifs <;> first | exact h | exact le_rfl | nlinarith [hr.1,hr.2]

omit [Fintype ι] in
theorem trial_mem (p : ι × ι) (hx : x ∈ Box) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    trial x p r ∈ Box := Icc_subset_Icc le_rfl hx.2 (trial_le p hx hr)

theorem cost_pos (E : Economy ι) (hx : x ∈ Box) (hp : ∀ i, 0 < x i)
    (p : ι × ι) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : 0 < cost E x p r := by
  unfold cost
  split
  · exact zero_lt_one
  rename_i h
  rcases hr.1.eq_or_lt with he|hl
  · subst r
    have ht : trial x p 0 < x := lt_of_le_not_ge (trial_le p hx hr).2
      fun hh => (hp p.2).not_ge (by simpa [trial] using hh p.2)
    have he := E.ext (trial_mem p hx hr) hx ht p.1 (by simp [trial,h])
    simpa using he
  exact add_pos_of_pos_of_nonneg hl (le_max_left _ _)

theorem cost_cont (E : Economy ι) (hx : x ∈ Box) (p : ι × ι) :
    ContinuousOn (cost E x p) (Icc 0 1) := by
  have hc : Continuous (trial x p) := by
    apply continuous_pi;intro i;unfold trial;split_ifs <;> fun_prop
  have hu := (continuous_apply p.1).comp_continuousOn
    (E.cont.comp hc.continuousOn (fun _ hr => trial_mem p hx hr))
  unfold cost
  by_cases h : p.1 = p.2
  · simp only [h,↓reduceIte];exact continuousOn_const
  simp only [h,↓reduceIte]
  exact continuousOn_id.add (continuousOn_const.sup (continuousOn_const.sub hu))

theorem cost_convex (E : Economy ι) (hx : x ∈ Box) (p : ι × ι) :
    ConvexOn ℝ (Icc 0 1) (cost E x p) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro r hr s hs a c ha hc he
  have hh : trial x p (a*r+c*s) = a • trial x p r+c • trial x p s := by
    ext i
    simp only [trial,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> linarith [congrArg (fun t => t*x i) he]
  have h := (E.conc p.1).2 (trial_mem p hx hr) (trial_mem p hx hs) ha hc he
  rw [← hh] at h
  simp only [cost,smul_eq_mul] at *
  split
  · linarith
  have hb (r : ℝ) := le_max_left (0:ℝ) (E.u x p.1-E.u (trial x p r) p.1)
  have hu (r : ℝ) := le_max_right (0:ℝ) (E.u x p.1-E.u (trial x p r) p.1)
  rw [add_comm,← le_sub_iff_add_le,max_le_iff]
  constructor
  · linarith [mul_nonneg ha (hb r),mul_nonneg hc (hb s)]
  linarith [mul_le_mul_of_nonneg_left (hu r) ha,mul_le_mul_of_nonneg_left (hu s) hc,
    congrArg (fun t => t*E.u x p.1) he]

theorem cost_witness (hx : x ∈ Box) (hp : ∀ i, 0 < x i) (hb : b ∈ Icc 0 x)
    (i j : ι) (hi : 0 < b i) (hj : b j = 0) (hg : E.u x i < E.u b i) :
    let r := 1-b i/x i
    r ∈ Icc (0:ℝ) 1 ∧ cost E x (i,j) r = r := by
  let r := 1-b i/x i
  have he : i ≠ j := fun e => hi.ne' (e.symm ▸ hj)
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (hp i)).mpr (hb.2 i)),sub_le_self _ (div_pos hi (hp i)).le⟩
  have ht : trial x (i,j) r i = b i := by simp [trial,r,he,mul_div_cancel₀ _ (hp i).ne']
  have hl : b ≤ trial x (i,j) r := by
    intro k
    by_cases h : k = i
    · subst k;exact ht.ge
    by_cases hk : k = j
    · subst k; simp [trial,hj]
    simpa [trial,h,hk] using hb.2 k
  have hu := hg.trans_le (E.own_mono (Icc_subset_Icc le_rfl hx.2 hb) (trial_mem _ hx hr) hl i ht.symm)
  refine ⟨hr,?_⟩
  change cost E x (i,j) r = r
  simp [cost,he,max_eq_left (sub_nonpos.mpr hu.le)]
end PublicGoods.Scale
