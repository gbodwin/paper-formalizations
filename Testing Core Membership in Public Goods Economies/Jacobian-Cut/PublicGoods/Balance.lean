import PublicGoods.Dual
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace PublicGoods
variable {ι : Type} [Fintype ι] {p : Price ι} {x v : Vec ι}

theorem flow_sum (p : Price ι) (v : Vec ι) : ∑ i, p (flow i v) = 0 := by
  rw [← map_sum]
  suffices ∑ i, flow i v = 0 by rw [this,map_zero]
  ext k j
  simp [Finset.sum_apply,flow,Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem flow_cont (i : ι) : Continuous (flow i) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro j
  by_cases h : k = i <;> by_cases h' : j = i <;>
    simp [flow,h,h',continuous_apply,continuous_const]
  exact (continuous_apply i).neg

omit [Fintype ι] in
theorem flow_mix (i : ι) (v w : Vec ι) (a b : ℝ) :
    flow i (a • v + b • w) = a • flow i v + b • flow i w := by
  ext k j
  by_cases h : k = i <;> by_cases h' : j = i <;> simp [flow,h,h']
  exact add_comm _ _

def Eligible (p : Price ι) (v : Vec ι) := ∀ i, p (diag i) = 0 → v i = 0
def LP (x : Vec ι) (p : Price ι) (ε : ℝ) :=
  {v ∈ Icc 0 x | Eligible p v ∧ ∀ i, -ε ≤ p (flow i v)}

theorem lp_convex (x : Vec ι) (p : Price ι) (ε : ℝ) : Convex ℝ (LP x p ε) := by
  rintro v ⟨hv,hs,hf⟩ w ⟨hw,hs',hf'⟩ a b ha hb he
  refine ⟨(convex_Icc _ _) hv hw ha hb he, fun i hi => ?_, fun i => ?_⟩
  · simp [hs i hi,hs' i hi]
  rw [flow_mix,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hf i) ha, mul_le_mul_of_nonneg_left (hf' i) hb,
    congrArg (fun r => r * ε) he]

theorem lp_compact (x : Vec ι) (p : Price ι) (ε : ℝ) : IsCompact (LP x p ε) := by
  have h : LP x p ε = Icc 0 x ∩
      (⋂ i, ⋂ (_ : p (diag i) = 0), {v : Vec ι | v i = 0}) ∩
      ⋂ i, {v : Vec ι | -ε ≤ p (flow i v)} := by
    ext v
    simp only [LP, Eligible, mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
  rw [h]
  exact (isCompact_Icc.inter_right (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const)).inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (p.continuous.comp (flow_cont i)))

namespace Economy
variable {E : Economy ι}
theorem active_price (hp : p ∈ E.Prices x) (hx : ∀ i, 0 < x i) :
    ∃ i, p (diag i) ≠ 0 := by
  by_contra! ha
  let Y : Rows ι := fun i j => if i = j then x j else 0
  have hy : ∀ i, Y i ∈ Icc 0 x := by
    intro i
    constructor <;> intro j <;> by_cases h : i = j <;> simp [Y,h,(hx j).le]
  let c := fun i => 1 - (E.u (Y i) i - E.u x i)
  have hh : ∀ i j, 0 < (E.margin x Y + ∑ i, c i • diag i) i j := by
    intro i j
    by_cases h : i = j
    · subst j
      simp [Finset.sum_apply,diag,margin,c]
    simp [Finset.sum_apply,diag,margin,h,Y,show ∀ k, ¬ (i = k ∧ j = k) from
      fun _ hh => h (hh.1.trans hh.2.symm),hx j]
  have hm := hp.1 _ hh
  rw [map_add,map_sum] at hm
  simp only [map_smul,ha,smul_zero,Finset.sum_const_zero,add_zero] at hm
  exact hm.not_ge (hp.2 _ hy)

theorem inactive_zero (hp : p ∈ E.Prices x) (hv : v ∈ Icc 0 x) (hs : Eligible p v)
    (i : ι) (hi : p (diag i) = 0) : p (flow i v) = 0 := by
  have hy : x - v ∈ Icc 0 x := ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
  have hh := row_bound hp (hv.1.trans hv.2) i hy
  rw [hi,mul_zero,add_zero,sub_sub_cancel] at hh
  apply le_antisymm hh
  rw [← map_zero p]
  apply price_mono hp
  intro k j
  by_cases h : k = i <;> by_cases h' : j = i <;>
    simp [flow,h,h',hs i hi,show 0 ≤ v j from hv.1 j]

theorem lp_hits (hp : p ∈ E.Prices x) (hx : ∀ i, 0 < x i) {ε : ℝ} (he : 0 < ε)
    (hv : v ∈ LP x p ε) (hm : IsMaxOn mass (LP x p ε) v) :
    ∃ i, v i = x i := by
  by_contra! hn
  have tight (i : ι) (hi : p (diag i) ≠ 0) : p (flow i v) ≤ -ε := by
    by_contra! hl
    let f := fun r : ℝ => fun j => if j = i then r else v j
    have hf : Continuous f := by
      apply continuous_pi; intro j
      by_cases h : j = i <;> simp [f,h,continuous_id',continuous_const]
    have fe : f (v i) = v := by ext j; by_cases h : j = i <;> simp [f,h]
    have hc : Continuous fun r => p (flow i (f r)) :=
      p.continuous.comp ((flow_cont i).comp hf)
    have hvi := lt_of_le_of_ne (hv.1.2 i) (hn i)
    have h0 : -ε < p (flow i (f (v i))) := by rwa [fe]
    have he1 : ∀ᶠ r in 𝓝[>] v i, v i < r := self_mem_nhdsWithin
    have he2 : ∀ᶠ r in 𝓝[>] v i, r < x i := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hvi)
    obtain ⟨r,h1,h2,h3⟩ := (he1.and (he2.and
        (hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds h0)))).exists
    have hlt : v i < r := h1
    have hle : v ≤ f r := by
      intro j; by_cases h : j = i <;> simp [f,h,hlt.le]
    have hvf : v < f r := ⟨hle,fun hh => hlt.not_ge (by simpa [f] using hh i)⟩
    apply (mass_strict hvf).not_ge
    apply hm
    refine ⟨⟨hv.1.1.trans hle,?_⟩,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simpa [f,h] using h2.le
      simpa [f,h] using hv.1.2 j
    · intro j hj
      have h : j ≠ i := fun h => hi (h ▸ hj)
      simp [f,h,hv.2.1 j hj]
    · intro j
      by_cases h : j = i
      · subst j; exact le_of_lt h3
      refine (hv.2.2 j).trans (price_mono hp ?_)
      intro k l
      by_cases hk : k = j <;> by_cases hl' : l = j <;>
        simp [flow,hk,hl',f,h]
      all_goals exact hle l
  obtain ⟨i,hi⟩ := active_price hp hx
  have hsum : ∑ j, p (flow j v) < ∑ _j : ι, (0:ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : p (diag j) = 0
      · exact (inactive_zero hp hv.1 hv.2.1 j hj).le
      exact (tight j hj).trans (neg_nonpos.mpr he.le)
    exact ⟨i,Finset.mem_univ _, (tight i hi).trans_lt (neg_neg_of_pos he)⟩
  simp [flow_sum] at hsum
end Economy
end PublicGoods
