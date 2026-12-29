import PublicGoods.TaxMarket
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace PublicGoods.Market
open Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {L : Jet ι} {a : Vec ι}

def Slack (a : Vec ι) := ∀ i, a i < 1

/-- Any nonnegative direction is feasible for sufficiently small forward steps. -/
theorem steps (ha : a ∈ Box) (hs : Slack a) {v : Vec ι} (hv : 0 ≤ v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • v ∈ Box := by
  have upper : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, a i + t * v i < 1 := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (fun t : ℝ => a i + t*v i) := by fun_prop
    exact c.continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa using hs i))
  filter_upwards [upper,self_mem_nhdsWithin] with t ht hp
  exact ⟨add_nonneg ha.1 (smul_nonneg (show 0 < t from hp).le hv),fun i => (ht i).le⟩

theorem strict_cross (ha : a ∈ Box) (hs : Slack a) (h : E.HasJet a L)
    {v : Vec ι} (hv : 0 < v) {i : ι} (hi : v i = 0) : 0 < L i v := by
  obtain ⟨t,hb,ht⟩ := ((steps ha hs hv.le).and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hp : 0 < t := ht
  have hg := E.ext ha hb (lt_add_of_pos_right _ (smul_pos hp hv)) i (by simp [hi])
  have hu := h.upper ha hb i
  rw [add_sub_cancel_left,map_smul,smul_eq_mul] at hu
  exact pos_of_mul_pos_right ((sub_pos.mpr hg).trans_le hu) hp.le

theorem inside_of_radial (ha : a ∈ Box) (hs : Slack a) (hne : a ≠ 0)
    (h : E.HasJet a L) (hr : Radial L a) : Inside a := by
  intro i
  refine ⟨lt_of_le_of_ne (ha.1 i) (fun he => ?_),hs i⟩
  have hp : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hne)
  exact (strict_cross ha hs h hp he.symm).ne (hr i).symm

variable [Nonempty ι]

/-- The radial characterization needs no separate assumption of strictly
positive actions, and no appeal to an equilibrium theorem. -/
theorem tax_iff_radial (ha : a ∈ Box) (hs : Slack a) (hne : a ≠ 0)
    (h : E.HasJet a L) : Lindahl Box E.u a ↔ Radial L a := by
  rw [tax_iff_budget ha]
  refine ⟨fun hb i => le_antisymm ?_ (budget_radial ha h hb i),fun hr =>
    radial_budget (inside_of_radial ha hs hne h hr) h hr⟩
  exact budget_slope h hb (steps ha hs ha.1) (fun _ he => he) i

omit [Nonempty ι] in
/-- If every radial component is nonnegative and one is positive, a
small extra contribution by its owner makes every derivative positive. -/
theorem radial_of_weak (ha : a ∈ Box) (hs : Slack a) (h : E.HasJet a L)
    (hw : E.WeakPareto a) (hr : ∀ i, 0 ≤ L i a) : Radial L a := by
  intro i
  refine le_antisymm (le_of_not_gt fun hi => ?_) (hr i)
  have hv : 0 < vertex i := by
    refine lt_of_le_of_ne (fun j => ?_) (fun he => ?_)
    · by_cases hj : j = i <;> simp [vertex,hj]
    · simpa [vertex] using congrFun he i
  have c : Continuous (fun t : ℝ => L i (a + t • vertex i)) := by fun_prop
  obtain ⟨r,hl,hp⟩ := ((c.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.eventually
    (lt_mem_nhds (show 0 < L i (a + (0:ℝ) • vertex i) by simpa using hi)) |>.and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hpos : 0 < r := hp
  let v := a + r • vertex i
  have hg (j : ι) : 0 < L j v := by
    by_cases he : j = i
    · subst j
      exact hl
    have hx := strict_cross ha hs h hv (i := j) (by simp [vertex,he])
    unfold v
    rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hr j) (mul_pos hpos hx)
  have hn : 0 ≤ v := add_nonneg ha.1 (smul_nonneg hpos.le hv.le)
  obtain ⟨t,hb,ht⟩ := ((steps ha hs hn).and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  apply (h.weak_iff ha).mp hw
  refine ⟨_,hb,fun j => ?_⟩
  rw [add_sub_cancel_left,map_smul,smul_eq_mul]
  exact mul_pos ht (hg j)

theorem tax_iff_certified (ha : a ∈ Box) (hs : Slack a) (hne : a ≠ 0)
    (h : E.HasJet a L) (hd : E.Smooth) :
    Lindahl Box E.u a ↔ E.Certified a L := by
  refine ⟨fun hb => budget_certificate ha h hd ((tax_iff_budget ha).mp hb),fun hc => ?_⟩
  exact (tax_iff_radial ha hs hne h).mpr
    (radial_of_weak ha hs h hc.1.weak (certified_radial_nonneg ha h hd hc))

theorem tax_iff_local (ha : Inside a) (h : E.HasJet a L) :
    Lindahl Box E.u a ↔ E.Certified a L :=
  (tax_iff_budget ha.box).trans (budget_local_iff ha h)
end PublicGoods.Market
