import PublicGoods.Local
set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {L : Jet ι} {a x y : Vec ι}

def CommonGain (a : Vec ι) (L : Jet ι) :=
  ∃ x ∈ Box, ∀ i, 0 < L i (x-a)

omit [Fintype ι] in
theorem segment_box (ha : a ∈ Box) (hx : x ∈ Box) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    a + t • (x-a) ∈ Box := by
  rw [show a + t • (x-a) = (1-t) • a + t • x by ext; simp; ring]
  exact (convex_Icc _ _) ha hx (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)

theorem HasJet.weak_iff (h : E.HasJet a L) (ha : a ∈ Box) :
    E.WeakPareto a ↔ ¬ CommonGain a L := by
  constructor
  · rintro hw ⟨b,hb,hg⟩
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
        0 < t⁻¹ • (E.u (a+t • (b-a)) i - E.u a i) :=
      eventually_all.mpr fun i =>
        ((h i).hasLineDerivAt (b-a)).tendsto_slope_zero_right.eventually (lt_mem_nhds (hg i))
    have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨r,hr,hlt,hp⟩ := (he.and (h1.and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ))))).exists
    have hr0 : 0 < r := hp
    apply hw _ (segment_box ha hb hr0.le hlt.le)
    intro i
    exact sub_pos.mp (pos_of_mul_pos_right (hr i) (inv_nonneg.mpr hr0.le))
  intro hn b hb hg
  exact hn ⟨b,hb,fun i => (sub_pos.mpr (hg i)).trans_le (h.upper ha hb i)⟩

theorem HasJet.radial_path (h : E.HasJet a L) (ha : a ∈ Box)
    (hr : ∀ i, 0 ≤ L i a) : JoinedIn (E.D a) a 0 := by
  apply JoinedIn.symm
  apply JoinedIn.ofLine (f := fun r : ℝ => r • a)
    (continuous_id'.smul continuous_const).continuousOn (by simp) (by simp)
  rintro _ ⟨r,hr',rfl⟩
  have hb : r • a ∈ Box := ⟨smul_nonneg hr'.1 ha.1,
    (smul_le_of_le_one_left ha.1 hr'.2).trans ha.2⟩
  refine ⟨hb,fun i => ?_⟩
  have hu := h.upper ha hb i
  rw [map_sub,map_smul,smul_eq_mul] at hu
  exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (mul_le_of_le_one_left (hr i) hr'.2)))

theorem HasJet.otherWeak (h : E.HasJet a L) (ha : a ∈ Box)
    (hx : x ∈ Box) (hy : y ∈ Box) (hl : x ≤ y) (i : ι) (he : x i = y i) :
    L i (x-a) ≤ L i (y-a) := by
  apply le_of_tendsto_of_tendsto ((h i).hasLineDerivAt (x-a)).tendsto_slope_zero_right
    ((h i).hasLineDerivAt (y-a)).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht hu
  have hp : 0 ≤ t := (show 0 < t from ht).le
  have h1 : t ≤ 1 := (show t < 1 from hu).le
  have hem := E.own_mono (segment_box ha hx hp h1) (segment_box ha hy hp h1)
    (add_le_add_right (smul_le_smul_of_nonneg_left (sub_le_sub_right hl a) hp) a)
    i (by simp [he])
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hem _) (inv_nonneg.mpr hp)

theorem HasJet.at_utility_cap (h : E.HasJet a L) (ha : a ∈ Box)
    (hx : x ∈ Box) (i : ι) (hi : E.u a i = 1) : L i (x-a) ≤ 0 := by
  apply le_of_tendsto ((h i).hasLineDerivAt (x-a)).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht hu
  have hp := (show 0 < t from ht).le
  have h1 := (show t < 1 from hu).le
  rw [hi]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp)
    (sub_nonpos.mpr ((E.range (segment_box ha hx hp h1)).2 i))

theorem HasJet.tangent_box (h : E.HasJet a L) (ha : a ∈ Box) (hx : x ∈ Box) :
    E.tangent a L x ∈ Box := by
  constructor
  · intro i
    change 0 ≤ E.u a i + sat (E.room a i) (L i (x-a))
    by_cases hn : L i (x-a) ≤ 0
    · rw [sat,ite_eq_left hn]
      linarith [h.upper ha hx i,show 0 ≤ E.u x i from (E.range hx).1 i]
    have hp := sat_mono (E.room_pos ha i) (lt_of_not_ge hn)
    rw [sat_zero] at hp
    exact add_nonneg ((E.range ha).1 i) hp.le
  intro i
  change E.u a i + sat (E.room a i) (L i (x-a)) ≤ 1
  by_cases he : E.u a i = 1
  · rw [sat,ite_eq_left (h.at_utility_cap ha hx i he)]
    linarith [h.at_utility_cap ha hx i he]
  have hs := sat_lt (E.room_pos ha i) (L i (x-a))
  rw [room,ite_eq_right he] at hs ⊢
  linarith

theorem tangent_concave (E : Economy ι) (ha : a ∈ Box) (L : Jet ι) (i : ι) :
    ConcaveOn ℝ Box (fun y => E.tangent a L y i) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ r s hr hs hrs
  have he : r • x + s • y - a = r • (x-a) + s • (y-a) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hrs,one_smul]
  have hc := (sat_concave (E.room_pos ha i)).2
    (mem_univ (L i (x-a))) (mem_univ (L i (y-a))) hr hs hrs
  simp only [tangent,he,map_add,map_smul,smul_eq_mul] at *
  linarith [congrArg (fun z => z * E.u a i) hrs]

/-- At the boundary the tangent need only have weak spillovers. A positive
weight on the original function restores strict spillovers. -/
def blend (ha : a ∈ Box) (h : E.HasJet a L) {r : ℝ} (hp : 0 < r) (hr : r ≤ 1) :
    Economy ι where
  u := fun x => r • E.u x + (1-r) • E.tangent a L x
  range := fun _ hx => (convex_Icc _ _) (E.range hx) (h.tangent_box ha hx)
    hp.le (sub_nonneg.mpr hr) (by ring)
  cont := (E.cont.const_smul r).add
    ((continuous_pi fun i => (E.tangent_diff ha L i).continuous).continuousOn.const_smul (1-r))
  ext := by
    intro x y hx hy hl i he
    have hs : E.tangent a L x i ≤ E.tangent a L y i :=
      add_le_add_right ((sat_mono (E.room_pos ha i)).monotone
        (h.otherWeak ha hx hy hl.le i he)) _
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (E.ext hx hy hl i he) hp)
      (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr))
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy p q hp' hq he
    have hu := (E.conc i).2 hx hy hp' hq he
    have ht := (E.tangent_concave ha L i).2 hx hy hp' hq he
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hu ht ⊢
    linarith [mul_le_mul_of_nonneg_left hu hp.le, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr)]

variable {r : ℝ}

theorem blend_value (ha : a ∈ Box) (h : E.HasJet a L) (hp : 0 < r) (hr : r ≤ 1) :
    (blend ha h hp hr).u a = E.u a := by
  ext i
  simp [blend,tangent]
  ring

theorem blend_smooth (ha : a ∈ Box) (h : E.HasJet a L) (hp : 0 < r) (hr : r ≤ 1)
    (hs : E.Smooth) : (blend ha h hp hr).Smooth :=
  fun i => ((hs i).const_smul r).add ((E.tangent_diff ha L i).const_smul (1-r))

theorem blend_jet (ha : a ∈ Box) (h : E.HasJet a L) (hp : 0 < r) (hr : r ≤ 1) :
    (blend ha h hp hr).HasJet a L := by
  intro i
  have hf : HasFDerivAt (fun y => L i (y-a)) (L i) a := by
    simp_rw [map_sub]
    exact (L i).hasFDerivAt.sub_const _
  have hs : HasDerivAt (sat (E.room a i)) 1 (L i (a-a)) := by
    simpa using sat_deriv (E.room_pos ha i)
  have hh := (hs.comp_hasFDerivAt a hf).const_add (E.u a i)
  rw [one_smul] at hh
  have ht := ((h i).const_smul r).add (hh.const_smul (1-r))
  rw [← add_smul,show r+(1-r)=1 by ring,one_smul] at ht
  exact ht

theorem certified_radial_nonneg (ha : a ∈ Box) (h : E.HasJet a L) (hs : E.Smooth)
    (hc : E.Certified a L) (i : ι) : 0 ≤ L i a := by
  by_contra! hn
  have ht : E.u a i < E.tangent a L 0 i := by
    have hh := sat_mono (E.room_pos ha i) (neg_pos.mpr hn)
    rw [sat_zero] at hh
    simpa [tangent] using hh
  let f (t : ℝ) := t * E.u 0 i + (1-t) * E.tangent a L 0 i
  have he : E.u a i < f 0 := by simpa [f] using ht
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨s,hs',hpos,hlt⟩ := (h1.and ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (hf.continuousWithinAt.tendsto.eventually (lt_mem_nhds he)))).exists
  have hp : 0 < s := hpos
  have hcore := hc.2 _ (blend_smooth ha h hp hs'.le hs) (blend_value ha h hp hs'.le)
    (blend_jet ha h hp hs'.le)
  have hh := hcore.ir.zero.2 i
  rw [blend_value] at hh
  exact (show E.u a i < f s from hlt).not_ge hh

theorem capped_local_iff [Nonempty ι] (ha : a ∈ Box) (h : E.HasJet a L) (hs : E.Smooth) :
    E.Certified a L ↔ (¬ CommonGain a L) ∧ ∀ i, 0 ≤ L i a := by
  constructor
  · exact fun hc => ⟨(h.weak_iff ha).mp hc.1.weak,certified_radial_nonneg ha h hs hc⟩
  rintro ⟨hn,hr⟩
  have stable (F : Economy ι) (hf : F.HasJet a L) : F.Core a :=
    core_of_path ha ((hf.weak_iff ha).mpr hn) (hf.radial_path ha hr)
  exact ⟨stable E h,fun F _ _ hf => stable F hf⟩

end PublicGoods.Economy
