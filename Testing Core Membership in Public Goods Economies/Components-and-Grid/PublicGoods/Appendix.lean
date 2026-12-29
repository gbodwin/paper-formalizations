import PublicGoods.ProgramFour
import PublicGoods.Approx
import PublicGoods.Local
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods
variable {ι : Type} [Fintype ι]

theorem claim3 {f : Vec ι → ℝ} (hf : ConcaveOn ℝ univ f)
    {D : Set (Vec ι)} (hd : Bornology.IsBounded D) :
    ∃ K, LipschitzOnWith K f D := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hd.closure)
    (hf.locallyLipschitz.locallyLipschitzOn (s := closure D))
  exact ⟨K,hK.mono subset_closure⟩

theorem lemma23 (X : ℕ → Set (Vec ι)) (hc : ∀ n, IsClosed (X n))
    (hb : ∀ n, Bornology.IsBounded (X n)) (hn : ∀ n, (X n).Nonempty)
    (hm : Antitone X) : (⋂ n, X n).Nonempty :=
  IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed X
    (fun n m => ⟨max n m,hm (le_max_left _ _),hm (le_max_right _ _)⟩)
    hn (fun n => Metric.isCompact_of_isClosed_isBounded (hc n) (hb n)) hc

namespace Economy
theorem claim6 {E : Economy ι} {a x : Vec ι} (hx : x ∈ E.D a)
    (hl : ∀ y, y < x → ¬ JoinedIn (E.D a) x y) :
    Supported {i | 0 < x i} x ∧ ∀ i, 0 < x i → E.u x i = E.u a i := by
  classical
  refine ⟨fun i hi => le_antisymm (le_of_not_gt hi) (hx.1.1 i), fun i hi =>
    le_antisymm (hx.2 i) (le_of_not_gt fun hu => ?_)⟩
  let f : ℝ → Vec ι := fun r j => if j = i then x i - r else x j
  have hf : Continuous f := by
    apply continuous_pi; intro j
    by_cases h : j = i <;> simp [f,h] <;> fun_prop
  have fe : f 0 = x := by ext j; by_cases h : j = i <;> simp [f,h]
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, f r ∈ Box ∧ f r < x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)]
      with r hr hr'
    have hp : 0 < r := hr
    have hrx : r < x i := hr'
    have hle : f r ≤ x := by
      intro j; by_cases h : j = i <;> simp [f,h,hp.le]
    refine ⟨⟨?_,hle.trans hx.1.2⟩,hle,?_⟩
    · intro j
      by_cases h : j = i
      · simp [f,h,hrx.le]
      simpa [f,h] using hx.1.1 j
    intro h
    have hh := h i
    simp [f] at hh
    linarith
  have ht : Tendsto f (𝓝[>] 0) (𝓝[Box] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [fe] using (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto,
      hlt.mono fun _ h => h.1⟩
  have he := ((continuous_apply i).continuousAt.tendsto.comp
    ((E.cont x hx.1).tendsto.comp ht)).eventually (gt_mem_nhds hu)
  obtain ⟨u,hp,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlt.and he)
  obtain ⟨r,hr,hr'⟩ := exists_between (show 0 < u from hp)
  apply hl (f r) (hsub ⟨hr,hr'⟩).1.2
  apply JoinedIn.ofLine (f := fun t : ℝ => f (t*r))
    (hf.comp (continuous_id'.mul continuous_const)).continuousOn (by simpa using fe) (by simp)
  rintro _ ⟨t,ht',rfl⟩
  rcases ht'.1.eq_or_lt with ht0|ht0
  · simpa [← ht0,fe] using hx
  obtain ⟨⟨hb,hl'⟩,hgi⟩ := hsub (show t*r ∈ Ioo 0 u from
    ⟨mul_pos ht0 hr,(mul_le_of_le_one_left hr.le ht'.2).trans_lt hr'⟩)
  refine ⟨hb,fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact le_of_lt hgi
  exact (E.ext hb hx.1 hl' j (by simp [f,hj])).le.trans (hx.2 j)
end Economy
end PublicGoods
