import PublicGoods.Components
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {a m x : Vec ι} {lo : ℝ}

/-- Localize the v7 relaxation argument to a thin band just below m. -/
def NoNear (E : Economy ι) (a m : Vec ι) (lo : ℝ) :=
  ∀ y ∈ Box, y ≤ m → lo < mass y → ¬ (∀ i, 0 < y i → E.u a i < E.u y i)

theorem near_relaxed (hx : x ∈ E.D a)
    (hc : NoNear E a m lo) (hxm : x ≤ m)
    {r ε : ℝ} (hr : lo ≤ r) (hrx : r ≤ mass x) (he : 0 < ε) :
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
  apply hc y hy (hyx.trans hxm) (hr.trans_lt hlt)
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

theorem near_slice (hc : NoNear E a m lo) (hx : x ∈ E.D a) (hxm : x ≤ m)
    {r : ℝ} (hr : lo ≤ r) (hrx : r ≤ mass x) :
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
    obtain ⟨y,hy,hx',hm,hb⟩ := near_relaxed hx hc hxm hr hrx ε.prop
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
theorem near_gain (hm : m ∈ E.D a) (hl : ∀ z, z < m → ¬ JoinedIn (E.D a) m z)
    (hr : lo < mass m) :
    ∃ y ∈ Box, y ≤ m ∧ lo < mass y ∧ ∀ i, 0 < y i → E.u a i < E.u y i := by
  by_contra h
  have hn : NoNear E a m lo := fun y hy he hg hu => h ⟨y,hy,he,hg,hu⟩
  let K := E.D a ∩ Iic m
  have hd : Slices.Descends K lo := by
    intro z hz r h0 hrz
    obtain ⟨w,hw,hwz,he⟩ := near_slice hn hz.1 hz.2 h0 hrz
    exact ⟨w,⟨hw,hwz.trans hz.2⟩,hwz,he⟩
  obtain ⟨w,_,hw,he,hj⟩ := Slices.path ((E.dominated_compact a).inter_right isClosed_Iic)
    hd (show m ∈ K from ⟨hm,mem_Iic.mpr le_rfl⟩) hr.le
  apply hl w (lt_of_le_of_ne hw (fun heq => hr.ne (he.symm.trans (congrArg mass heq))))
  obtain ⟨γ,hγ⟩ := hj.symm
  exact ⟨γ,fun t => (hγ t).1⟩

/-- The positive support of any nonzero lower envelope point blocks, with
arbitrarily small total action loss. The target is the original profile a. -/
theorem lower_blocks (hm : m ∈ E.D a) (hl : ∀ z, z < m → ¬ JoinedIn (E.D a) m z)
    (hne : m ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ y ≤ m, mass m - mass y < ε ∧ E.Blocks a {i | 0 < m i} y ∧
      ∀ i, 0 < m i → 0 < y i ∧ y i < m i := by
  classical
  let C := {i | 0 < m i}
  have hc : C.Nonempty := by
    by_contra h
    exact hne (le_antisymm (fun i => le_of_not_gt fun ha => h ⟨i,ha⟩) hm.1.1)
  let _ : Nonempty C := hc.to_subtype
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun i : C => m i) Finset.univ_nonempty
  have hjp : 0 < m j := j.prop
  obtain ⟨y,hy,hle,hg,hu⟩ := near_gain hm hl
    (sub_lt_self (mass m) (lt_min he hjp))
  have hs : ∀ i ∈ C, 0 < y i := by
    intro i hi
    have hb := (min_le_right ε (m j)).trans (hj ⟨i,hi⟩ (Finset.mem_univ _))
    change min ε (m j) ≤ m i at hb
    linarith [diff_le_mass hle i]
  have hb : E.Blocks a C y :=
    ⟨hc,hy,fun i hi => le_antisymm ((hle i).trans (le_of_not_gt hi)) (hy.1 i),
      fun i hi => hu i (hs i hi)⟩
  exact ⟨y,hle,by linarith [min_le_left ε (m j)],hb,fun i hi => ⟨hs i hi,hb.strict hm hle i hi⟩⟩

theorem component_witness (hx : x ∈ E.D a) (hn : ¬ JoinedIn (E.D a) x 0) :
    ∃ m, IsLeast (pathComponentIn (E.D a) x) m ∧ m ≠ 0 ∧
      (∀ i, 0 < m i → E.u m i = E.u a i) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y ≤ m, mass m - mass y < ε ∧ E.Blocks a {i | 0 < m i} y ∧
        ∀ i, 0 < m i → 0 < y i ∧ y i < m i := by
  obtain ⟨_,_,m,hm,_,hu⟩ := footnote7 hx
  have hj : JoinedIn (E.D a) x m := hm.1
  have hne : m ≠ 0 := fun he => hn (he ▸ hj)
  exact ⟨m,hm,hne,hu,fun _ he => lower_blocks hj.target_mem
    (fun _ h hp => h.not_ge (hm.2 (hj.trans hp))) hne he⟩

theorem lemma26_via_components (hc : E.Core a) : IsPathConnected (E.D a) := by
  refine ⟨0,hc.ir.zero,fun x hx => JoinedIn.symm ?_⟩
  by_contra hn
  obtain ⟨m,_,_,_,h⟩ := component_witness hx hn
  obtain ⟨y,_,_,hb,_⟩ := h 1 zero_lt_one
  exact hc _ y hb
end PublicGoods.Economy
