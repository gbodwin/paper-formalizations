import PublicGoods.Model

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods
variable {ι : Type} [Fintype ι]

def mass (x : Vec ι) : ℝ := ∑ i, x i

theorem mass_cont : Continuous (mass (ι := ι)) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

theorem mass_strict : StrictMono (mass (ι := ι)) := by
  intro x y h
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, y i ≤ x i from h.not_ge)
  exact Finset.sum_lt_sum (fun j _ => h.le j) ⟨i, Finset.mem_univ _, lt_of_not_ge hi⟩

@[simp] theorem mass_zero : mass (0 : Vec ι) = 0 := by simp [mass]

namespace Economy
variable {E : Economy ι} {a x : Vec ι}

/-- A small unilateral decrease preserves a strict lower bound on total production
and a strict upper bound on the agent's own utility. -/
theorem drop_one (E : Economy ι) (hx : x ∈ Box) (i : ι) (hi : 0 < x i)
    {r b : ℝ} (hr : r < mass x) (hb : E.u x i < b) :
    ∃ y ∈ Box, y < x ∧ r ≤ mass y ∧ E.u y i < b ∧ ∀ j, j ≠ i → y j = x j := by
  classical
  let f : ℝ → Vec ι := fun t j => if j = i then t else x j
  have cf : Continuous f := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simp [f,h,continuous_id']
    · simp [f,h,continuous_const]
  have fe : f (x i) = x := by ext j; by_cases h : j = i <;> simp [f,h]
  have ft : Tendsto f (𝓝[<] x i) (𝓝 x) := by
    simpa only [fe] using (cf.continuousWithinAt (s := Iio (x i)) (x := x i)).tendsto
  have ev : ∀ᶠ t in 𝓝[<] x i, f t ∈ Box ∧ f t < x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hi)]
      with t ht h0
    have hlt : t < x i := ht
    have hle : f t ≤ x := by
      intro j
      by_cases h : j = i <;> simp [f,h,hlt.le]
    refine ⟨⟨?_, hle.trans hx.2⟩, hle, fun hn => hlt.not_ge ?_⟩
    · intro j
      by_cases h : j = i
      · simpa [f,h] using (show 0 < t from h0).le
      · simpa [f,h] using hx.1 j
    · simpa [f] using hn i
  have ut := (continuous_apply i).continuousAt.tendsto.comp
    ((E.cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ft,
      ev.mono fun _ h => h.1⟩))
  have mt := mass_cont.continuousAt.tendsto.comp ft
  obtain ⟨t, ⟨ht, hl⟩, hm, hu⟩ := (ev.and
    ((mt.eventually (lt_mem_nhds hr)).and (ut.eventually (gt_mem_nhds hb)))).exists
  exact ⟨f t, ht, hl, le_of_lt hm, hu, fun j hj => by simp [f,hj]⟩

theorem Core.relaxed (hc : E.Core a) (hx : x ∈ E.D a)
    {r ε : ℝ} (hr : 0 ≤ r) (hrx : r ≤ mass x) (he : 0 < ε) :
    ∃ y ∈ Box, y ≤ x ∧ mass y = r ∧ E.u y ≤ fun i => E.u a i + ε := by
  let b : Vec ι := fun i => E.u a i + ε
  let K := {y ∈ Box | E.u y ≤ b} ∩ Iic x ∩ {y | r ≤ mass y}
  have hK : IsCompact K := by
    have h1 := (isClosed_Icc : IsClosed (Box (ι := ι))).isClosed_le E.cont
      (continuousOn_const (c := b))
    exact (((isCompact_Icc : IsCompact (Box (ι := ι))).of_isClosed_subset h1
      (fun _ h => h.1)).inter_right isClosed_Iic).inter_right
      (isClosed_le continuous_const mass_cont)
  have xK : x ∈ K := ⟨⟨⟨hx.1, fun i => (hx.2 i).trans (le_add_of_nonneg_right he.le)⟩,
      mem_Iic.mpr le_rfl⟩, hrx⟩
  obtain ⟨y, ⟨⟨⟨hy,hyb⟩,hyx⟩,hry⟩,hmin⟩ :=
    hK.exists_isMinOn ⟨x,xK⟩ mass_cont.continuousOn
  refine ⟨y, hy, hyx, le_antisymm (le_of_not_gt fun hlt => ?_) hry, hyb⟩
  let C := {i | 0 < y i}
  have hne : C.Nonempty := by
    by_contra hn
    have hz : y = 0 := le_antisymm (fun i => le_of_not_gt fun h => hn ⟨i,h⟩) hy.1
    simp [hz, hr.not_gt] at hlt
  apply hc C y
  refine ⟨hne, hy, fun i hi => le_antisymm (le_of_not_gt hi) (hy.1 i), ?_⟩
  intro i hi
  by_contra! hbad
  obtain ⟨z,hz,hzy,hrz,hzi,hfix⟩ := E.drop_one hy i hi hlt
    (hbad.trans_lt (lt_add_of_pos_right _ he))
  apply (mass_strict hzy).not_ge
  apply hmin
  refine ⟨⟨⟨hz, ?_⟩, hzy.le.trans hyx⟩,hrz⟩
  intro j
  by_cases hj : j = i
  · subst j; exact hzi.le
  exact (E.ext hz hy hzy j (hfix j hj)).le.trans (hyb j)

theorem Core.slice (hc : E.Core a) (hx : x ∈ E.D a)
    {r : ℝ} (hr : 0 ≤ r) (hrx : r ≤ mass x) :
    ∃ y ∈ E.D a, y ≤ x ∧ mass y = r := by
  let K := fun ε : Set.Ioi (0 : ℝ) =>
    {y ∈ Box | E.u y ≤ fun i => E.u a i + ε.val} ∩ Iic x ∩ {y | mass y = r}
  have hcl : ∀ ε, IsClosed (K ε) := fun ε =>
    (((isClosed_Icc : IsClosed (Box (ι := ι))).isClosed_le E.cont
      continuousOn_const).inter isClosed_Iic).inter (isClosed_eq mass_cont continuous_const)
  have hcp : ∀ ε, IsCompact (K ε) := fun ε =>
    (isCompact_Icc : IsCompact (Box (ι := ι))).of_isClosed_subset (hcl ε) (fun _ h => h.1.1.1)
  have hd : Directed (· ⊇ ·) K := by
    have hm : Monotone K := by
      intro e f hef y h
      exact ⟨⟨⟨h.1.1.1, fun i => (h.1.1.2 i).trans (add_le_add_right (show e.val ≤ f.val from hef) _)⟩,h.1.2⟩,h.2⟩
    exact fun e f => ⟨min e f, hm (min_le_left _ _), hm (min_le_right _ _)⟩
  have hn : ∀ ε, (K ε).Nonempty := by
    intro ε
    obtain ⟨y,hy,hx',hm,hb⟩ := hc.relaxed hx hr hrx ε.prop
    exact ⟨y,⟨⟨hy,hb⟩,hx'⟩,hm⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hn hcp hcl
  have hall := mem_iInter.mp hy
  have h := hall ⟨1,mem_Ioi.mpr zero_lt_one⟩
  refine ⟨y,⟨h.1.1.1, ?_⟩,h.1.2,h.2⟩
  intro i
  by_contra! hi
  have hh := (hall ⟨(E.u y i - E.u a i)/2, by apply mem_Ioi.mpr; linarith⟩).1.1.2 i
  change E.u y i ≤ E.u a i + (E.u y i - E.u a i)/2 at hh
  linarith
end Economy
end PublicGoods
