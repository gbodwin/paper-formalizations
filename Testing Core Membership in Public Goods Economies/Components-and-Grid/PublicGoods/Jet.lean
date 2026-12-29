import PublicGoods.Saturate
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods
variable {ι : Type} [Fintype ι]

abbrev Jet (ι : Type) [Fintype ι] := ι → (Vec ι →L[ℝ] ℝ)
def Inside (a : Vec ι) := ∀ i, 0 < a i ∧ a i < 1
def Radial (L : Jet ι) (a : Vec ι) := ∀ i, L i a = 0

variable {a x : Vec ι}
omit [Fintype ι] in
theorem Inside.box (ha : Inside a) : a ∈ Box :=
  ⟨fun i => (ha i).1.le,fun i => (ha i).2.le⟩

theorem Inside.eventually (ha : Inside a) (v : Vec ι) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • v ∈ Box := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, a i + t * v i ∈ Ioo (0:ℝ) 1 := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (fun t : ℝ => a i + t * v i) :=
      continuous_const.add (continuous_id'.mul continuous_const)
    exact c.continuousWithinAt.tendsto.eventually
      (isOpen_Ioo.mem_nhds (by simpa using ha i))
  exact h.mono fun _ ht => ⟨fun i => (ht i).1.le,fun i => (ht i).2.le⟩

namespace Economy
variable {E : Economy ι} {L : Jet ι}

def HasJet (E : Economy ι) (a : Vec ι) (L : Jet ι) :=
  ∀ i, HasFDerivAt (fun y => E.u y i) (L i) a
def Smooth (E : Economy ι) := ∀ i, Differentiable ℝ (fun y => E.u y i)

theorem HasJet.upper (h : E.HasJet a L) (ha : a ∈ Box) (hx : x ∈ Box) (i : ι) :
    E.u x i - E.u a i ≤ L i (x-a) := by
  apply ge_of_tendsto ((h i).hasLineDerivAt (x-a)).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
  have hp : 0 < t := ht
  have hq : t < 1 := ht'
  have he : a + t • (x-a) = (1-t) • a + t • x := by
    ext j; simp; ring
  simp only [smul_eq_mul, he]
  apply (le_inv_mul_iff₀ hp).mpr
  have hc := (E.conc i).2 ha hx (sub_nonneg.mpr hq.le) hp.le (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hc
  linarith

theorem HasJet.at_cap (h : E.HasJet a L) (ha : Inside a) (i : ι) (hi : E.u a i = 1)
    (v : Vec ι) : L i v = 0 := by
  have hn (w : Vec ι) : L i w ≤ 0 := by
    apply le_of_tendsto ((h i).hasLineDerivAt w).tendsto_slope_zero_right
    filter_upwards [ha.eventually w,self_mem_nhdsWithin] with t ht hp
    simp only [smul_eq_mul,hi]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show 0 < t from hp).le)
      (sub_nonpos.mpr ((E.range ht).2 i))
  exact le_antisymm (hn v) (by simpa using hn (-v))

theorem HasJet.other (h : E.HasJet a L) (ha : Inside a)
    (i : ι) {v : Vec ι} (hv : 0 < v) (he : v i = 0) : 0 < L i v := by
  obtain ⟨t,ht,hb⟩ := ((ha.eventually v).and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hp : 0 < t := hb
  have hl : a < a + t • v := lt_add_of_pos_right _ (smul_pos hp hv)
  have hu := E.ext ha.box ht hl i (by simp [he])
  have hj := h.upper ha.box ht i
  rw [add_sub_cancel_left,map_smul,smul_eq_mul] at hj
  exact pos_of_mul_pos_right ((sub_pos.mpr hu).trans_le hj) hp.le

theorem HasJet.core [Nonempty ι] (h : E.HasJet a L) (ha : Inside a) (hr : Radial L a) :
    E.Core a := by
  have hw : E.WeakPareto a := by
    intro y hy hg
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => y i / a i) Finset.univ_nonempty
    let r := y i / a i
    have hle : y ≤ r • a := fun j =>
      (div_le_iff₀ (ha j).1).mp (hi j (Finset.mem_univ j))
    have hev : (r • a - y) i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (ha i).1.ne')
    have hv : 0 ≤ r • a - y := sub_nonneg.mpr hle
    have hl : 0 ≤ L i (r • a - y) := by
      rcases hv.eq_or_lt with he|ht
      · rw [← he,map_zero]
      exact (h.other ha i ht hev).le
    have hu := h.upper ha.box hy i
    rw [map_sub,map_smul,hr i,smul_zero] at hl
    rw [map_sub,hr i] at hu
    linarith [hg i]
  apply core_of_path ha.box hw
  apply JoinedIn.symm
  apply JoinedIn.ofLine (f := fun r : ℝ => r • a)
    (continuous_id'.smul continuous_const).continuousOn (by simp) (by simp)
  rintro _ ⟨r,hr',rfl⟩
  have hb : r • a ∈ Box := ⟨smul_nonneg hr'.1 ha.box.1,
    (smul_le_of_le_one_left ha.box.1 hr'.2).trans ha.box.2⟩
  refine ⟨hb,fun i => ?_⟩
  have hu := h.upper ha.box hb i
  rw [map_sub,map_smul,hr i,smul_zero,sub_zero] at hu
  exact sub_nonpos.mp hu

end Economy
end PublicGoods
