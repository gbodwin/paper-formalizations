import PublicGoods.Directional
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {x v a t : Vec ι} {L : Jet ι}

def raySet (E : Economy ι) (x : Vec ι) : Set (Vec ι) :=
  {v ∈ Icc 0 x | ∀ r ∈ Icc (0:ℝ) 1, E.u (x-r • v) ≤ E.u x}

def jacSet (x : Vec ι) (L : Jet ι) := {v ∈ Icc 0 x | ∀ i, 0 ≤ L i v}

theorem ray_hit (hx : x ∈ Box) (hp : Positive x)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    ∃ v ∈ E.raySet x, ∃ i, v i = x i := by
  obtain ⟨p,hp'⟩ := prices_exist hx hn
  obtain ⟨v,hv,hi⟩ := hit_exists hp' hp
  exact ⟨v,⟨hv.1,fun r hr => lemma20 hp' hx
    (scale_lp hv hr.1 ((smul_le_of_le_one_left hv.1.1 hr.2).trans hv.1.2))⟩,hi⟩

theorem ray_safe [Nonempty ι] (ha : a ∈ Box) (ht : E.u a ≤ t) (ho : E.Opt a t x)
    (hn : E.gain t x ≤ 0) (hv : v ∈ E.raySet x) {i : ι} (hi : v i = x i)
    {b : Vec ι} (hb : E.Possible a t b) : b i = 0 := by
  have hx : x ∈ Box := ⟨ho.1.1,ho.1.2.trans ha.2⟩
  have hl := lemma19 ha ho hn hb.1 hb.2
  have he := (lemma18 ha ht ho hn).1
  have hp : JoinedIn (E.D x) x (x-v) := by
    apply JoinedIn.ofLine (f := fun r : ℝ => x - r • v)
      (continuous_const.sub (continuous_id'.smul continuous_const)).continuousOn
      (by simp) (by simp)
    rintro _ ⟨r,hr,rfl⟩
    have hle := (smul_le_of_le_one_left hv.1.1 hr.2).trans hv.1.2
    exact ⟨⟨sub_nonneg.mpr hle,(sub_le_self _ (smul_nonneg hr.1 hv.1.1)).trans hx.2⟩,hv.2 r hr⟩
  by_contra h
  have hd : E.Blocks x {j | 0 < b j} b :=
    ⟨⟨i,lt_of_le_of_ne (hb.1.1 i) (Ne.symm h)⟩,⟨hb.1.1,hl.trans hx.2⟩,
      fun j hj => le_antisymm (le_of_not_gt hj) (hb.1.1 j),fun j hj => (he j).trans_lt (hb.2 j hj)⟩
  exact h (le_antisymm (by simpa [hi] using (lemma11 hd hp hl).le i) (hb.1.1 i))

theorem HasJet.ray_eq (h : E.HasJet x L) (hx : x ∈ Box) : E.raySet x = jacSet x L := by
  ext v
  constructor
  · intro hv
    refine ⟨hv.1,fun i => neg_nonpos.mp ?_⟩
    rw [← map_neg]
    apply le_of_tendsto ((h i).hasLineDerivAt (-v)).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr hb
    have hr' : 0 < r := hr
    have hb' : r < 1 := hb
    simp only [smul_neg,← sub_eq_add_neg,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr'.le)
      (sub_nonpos.mpr (hv.2 r ⟨hr'.le,hb'.le⟩ i))
  intro hv
  refine ⟨hv.1,fun r hr i => ?_⟩
  have hle := (smul_le_of_le_one_left hv.1.1 hr.2).trans hv.1.2
  have hb : x-r • v ∈ Box :=
    ⟨sub_nonneg.mpr hle,(sub_le_self _ (smul_nonneg hr.1 hv.1.1)).trans hx.2⟩
  have hu := h.upper hx hb i
  rw [sub_right_comm,sub_self,zero_sub,map_neg,map_smul,smul_eq_mul] at hu
  exact sub_nonpos.mp (hu.trans (neg_nonpos.mpr (mul_nonneg hr.1 (hv.2 i))))

theorem jac_convex (x : Vec ι) (L : Jet ι) : Convex ℝ (jacSet x L) := by
  intro v hv w hw r s hr hs he
  refine ⟨(convex_Icc _ _) hv.1 hw.1 hr hs he,fun i => ?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg hr (hv.2 i)) (mul_nonneg hs (hw.2 i))

theorem jac_hits (h : E.HasJet x L) (hx : x ∈ Box) (hp : Positive x)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i)
    (hv : v ∈ jacSet x L) (hm : IsMaxOn mass (jacSet x L) v) : ∃ i, v i = x i := by
  have he := ray_hit hx hp hn
  rw [h.ray_eq hx] at he
  obtain ⟨w,hw,i,hi⟩ := he
  have hpos : 0 < w := lt_of_le_not_ge hw.1.1 (fun h => (hp i).not_ge (hi.ge.trans (h i)))
  have hmv : mass 0 < mass v := (mass_strict hpos).trans_le (hm hw)
  have hvpos : 0 < v := lt_of_le_not_ge hv.1.1 fun h => hmv.not_ge (mass_strict.monotone h)
  by_contra! hn
  have hlt : ∀ j, (1:ℝ) * v j < x j := fun j =>
    by simpa using lt_of_le_of_ne (hv.1.2 j) (hn j)
  have hall : ∀ᶠ r in 𝓝[>] (1:ℝ), ∀ j, r * v j < x j := by
    apply eventually_all.mpr
    intro j
    exact (continuous_id'.mul (continuous_const (y := v j))).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (hlt j))
  obtain ⟨r,hr,he⟩ := (hall.and (eventually_mem_nhdsWithin (s := Ioi (1:ℝ)))).exists
  have h1 : 1 < r := he
  have hmem : r • v ∈ jacSet x L := by
    refine ⟨⟨smul_nonneg (zero_le_one.trans h1.le) hv.1.1,fun j => (hr j).le⟩,fun j => ?_⟩
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (zero_le_one.trans h1.le) (hv.2 j)
  exact (mass_strict (lt_smul_of_one_lt_left hvpos h1)).not_ge (hm hmem)
end PublicGoods.Economy
