import PublicGoods.Characterization
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {x a t : Vec ι} {E : Economy ι}

theorem raise_one (E : Economy ι) (ha : a ∈ Box) (hx : x ∈ Icc 0 a)
    (i : ι) (hi : x i < a i) {b : ℝ} (hb : b < E.u x i) :
    ∃ y ∈ Icc 0 a, x < y ∧ b < E.u y i ∧ ∀ j, j ≠ i → y j = x j := by
  classical
  let f : ℝ → Vec ι := fun t j => if j = i then t else x j
  have cf : Continuous f := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simp [f,h,continuous_id']
    · simp [f,h,continuous_const]
  have fe : f (x i) = x := by ext j; by_cases h : j = i <;> simp [f,h]
  have ft : Tendsto f (𝓝[>] x i) (𝓝 x) := by
    simpa only [fe] using (cf.continuousWithinAt (s := Ioi (x i)) (x := x i)).tendsto
  have ev : ∀ᶠ r in 𝓝[>] x i, f r ∈ Icc 0 a ∧ x < f r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)]
      with r hr h0
    have hlt : x i < r := hr
    have hle : x ≤ f r := by
      intro j
      by_cases h : j = i <;> simp [f,h,hlt.le]
    refine ⟨⟨hx.1.trans hle, ?_⟩, hle, fun hn => hlt.not_ge ?_⟩
    · intro j
      by_cases h : j = i
      · simpa [f,h] using (show r < a i from h0).le
      · simpa [f,h] using hx.2 j
    · simpa [f] using hn i
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  have ut := (continuous_apply i).continuousAt.tendsto.comp
    ((E.cont x (sub hx)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ft,
      ev.mono fun _ h => sub h.1⟩))
  obtain ⟨r, ⟨hr, hl⟩, hu⟩ := (ev.and (ut.eventually (lt_mem_nhds hb))).exists
  exact ⟨f r, hr, hl, hu, fun j hj => by simp [f,hj]⟩

theorem interior_pareto (ha : a ∈ Box) (hcap : ∀ i, a i < 1) (hw : E.WeakPareto a) :
    E.Pareto a := by
  intro y hy h
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ j, E.u y j ≤ E.u a j from h.not_ge)
  let z := (1/2 : ℝ) • a + (1/2 : ℝ) • y
  have hz : z ∈ Box := (convex_Icc _ _) ha hy (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu (j : ι) : 1/2 * E.u a j + 1/2 * E.u y j ≤ E.u z j :=
    (E.conc j).2 ha hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hzi : z i < (1 : Vec ι) i := by
    change 1/2 * a i + 1/2 * y i < 1
    linarith [hcap i, show y i ≤ 1 from hy.2 i]
  obtain ⟨w,hw',hl,hwi,he⟩ := E.raise_one ⟨zero_le_one,le_rfl⟩ hz i hzi
    (show E.u a i < E.u z i by linarith [hu i])
  apply hw w hw'
  intro j
  by_cases hj : j = i
  · subst j; exact hwi
  exact lt_of_le_of_lt (by linarith [h.le j, hu j]) (E.ext hz hw' hl j (he j hj).symm)

theorem theorem9 [Nonempty ι] (ha : a ∈ Box) (hcap : ∀ i, a i < 1) :
    E.Core a ↔ E.Pareto a ∧ E.IR a ∧ IsPathConnected (E.D a) :=
  ⟨fun h => ⟨interior_pareto ha hcap h.weak, h.ir, lemma26 h⟩,
    fun h => theorem9_reverse ha h.1 h.2.1 h.2.2⟩

variable [Nonempty ι]

def gain (E : Economy ι) (t x : Vec ι) :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => E.u x i - t i)

theorem gain_le (E : Economy ι) (t x : Vec ι) (i : ι) : E.gain t x ≤ E.u x i - t i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem gain_lt {r : ℝ} : r < E.gain t x ↔ ∀ i, r < E.u x i - t i := by
  simp [gain,Finset.lt_inf'_iff]

theorem gain_concave (E : Economy ι) (t : Vec ι) (ha : a ∈ Box) :
    ConcaveOn ℝ (Icc 0 a) (E.gain t) := by
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  refine ⟨convex_Icc _ _, ?_⟩
  intro y hy z hz p q hp hq he
  apply (Finset.le_inf'_iff _ _).mpr
  intro i _
  simp only [smul_eq_mul]
  have hu : p * E.u y i + q * E.u z i ≤ E.u (p • y + q • z) i :=
    (E.conc i).2 (sub hy) (sub hz) hp hq he
  linarith [mul_le_mul_of_nonneg_left (E.gain_le t y i) hp,
    mul_le_mul_of_nonneg_left (E.gain_le t z i) hq, congrArg (fun r => r * t i) he]

def Opt (E : Economy ι) (a t x : Vec ι) := x ∈ Icc 0 a ∧ IsMaxOn (E.gain t) (Icc 0 a) x

theorem program3 (E : Economy ι) (t : Vec ι) (ha : a ∈ Box) : ∃ x, E.Opt a t x := by
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  have h : ContinuousOn (E.gain t) (Icc 0 a) := by
    have c := ContinuousOn.finset_inf' (f := fun i z => E.u z i - t i)
      Finset.univ_nonempty (t := Icc 0 a) (fun i _ =>
        ((continuous_apply i).comp_continuousOn (E.cont.mono sub)).sub continuousOn_const)
    convert c using 1
    ext z
    simp [gain, Finset.inf'_apply]
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.1) h

theorem Opt.improve (h : E.Opt a t x) (ha : a ∈ Box) (i : ι) (hi : x i < a i)
    (hu : E.gain t x < E.u x i - t i) : False := by
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  obtain ⟨y,hy,hl,hyi,he⟩ := E.raise_one ha h.1 i hi (lt_sub_iff_add_lt.mp hu)
  apply (show E.gain t y ≤ E.gain t x from h.2 hy).not_gt
  apply gain_lt.mpr
  intro j
  by_cases hj : j = i
  · subst j; exact lt_sub_iff_add_lt.mpr hyi
  exact (E.gain_le t x j).trans_lt (sub_lt_sub_right
    (E.ext (sub h.1) (sub hy) hl j (he j hj).symm) _)

theorem lemma18 (ha : a ∈ Box) (ht : E.u a ≤ t) (h : E.Opt a t x)
    (hn : E.gain t x ≤ 0) : E.u x ≤ t ∧ ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i := by
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  constructor
  · intro i
    rcases (h.1.2 i).eq_or_lt with he|hl
    · exact (E.own_mono (sub h.1) ha h.1.2 i he).trans (ht i)
    exact le_of_not_gt fun hi => h.improve ha i hl (hn.trans_lt (sub_pos.mpr hi))
  intro y hy hg
  apply (show E.gain t y ≤ E.gain t x from h.2 (show y ∈ Icc 0 a from ⟨hy.1,hy.2.trans h.1.2⟩)).not_gt
  exact gain_lt.mpr fun i => (E.gain_le t x i).trans_lt (sub_lt_sub_right (hg i) _)

theorem lemma19 (ha : a ∈ Box) (h : E.Opt a t x) (hn : E.gain t x ≤ 0)
    {b : Vec ι} (hb : b ∈ Icc 0 a) (hg : ∀ i, 0 < b i → t i < E.u b i) : b ≤ x := by
  by_contra hle
  have hz : x ⊔ b ∈ Icc 0 a := ⟨h.1.1.trans le_sup_left, sup_le h.1.2 hb.2⟩
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  apply (show E.gain t (x ⊔ b) ≤ E.gain t x from h.2 hz).not_gt
  apply gain_lt.mpr
  intro i
  rcases le_or_gt (b i) (x i) with hl|hl
  · have hu := E.ext (sub h.1) (sub hz)
      (lt_of_le_not_ge le_sup_left (fun hh => hle (le_sup_right.trans hh))) i (by simp [hl])
    exact (E.gain_le t x i).trans_lt (sub_lt_sub_right hu _)
  exact hn.trans_lt (sub_pos.mpr ((hg i ((h.1.1 i).trans_lt hl)).trans_le
    (E.own_mono (sub hb) (sub hz) le_sup_right i (by simp [hl.le]))))
end PublicGoods.Economy
