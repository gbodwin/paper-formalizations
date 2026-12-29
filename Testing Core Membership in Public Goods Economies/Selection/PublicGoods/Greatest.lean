import PublicGoods.Tester
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] [Nonempty ι] {E : Economy ι} {a t x y : Vec ι}

theorem Opt.box (h : E.Opt a t x) (ha : a ∈ Box) : x ∈ Box :=
  ⟨h.1.1,h.1.2.trans ha.2⟩

theorem Opt.same_gain (hx : E.Opt a t x) (hy : E.Opt a t y) :
    E.gain t x = E.gain t y := le_antisymm (hy.2 hx.1) (hx.2 hy.1)

/-- Incomparable maximizers would have a strictly better coordinatewise join. -/
theorem Opt.chain (hx : E.Opt a t x) (hy : E.Opt a t y) (ha : a ∈ Box) :
    x ≤ y ∨ y ≤ x := by
  by_contra! h
  have hz : x ⊔ y ∈ Icc 0 a := ⟨hx.1.1.trans le_sup_left,sup_le hx.1.2 hy.1.2⟩
  have hz' : x ⊔ y ∈ Box := ⟨hz.1,hz.2.trans ha.2⟩
  have hxl : x < x ⊔ y := lt_of_le_not_ge le_sup_left fun he => h.2 (le_sup_right.trans he)
  have hyl : y < x ⊔ y := lt_of_le_not_ge le_sup_right fun he => h.1 (le_sup_left.trans he)
  apply (show E.gain t (x ⊔ y) ≤ E.gain t x from hx.2 hz).not_gt
  apply gain_lt.mpr
  intro i
  rcases le_total (y i) (x i) with hi|hi
  · exact (E.gain_le t x i).trans_lt (sub_lt_sub_right
      (E.ext (hx.box ha) hz' hxl i (max_eq_left hi).symm) _)
  rw [hx.same_gain hy]
  exact (E.gain_le t y i).trans_lt (sub_lt_sub_right
    (E.ext (hy.box ha) hz' hyl i (max_eq_right hi).symm) _)

/-- If one's own coordinate increases between maximizers it was not at
the cap and its previous gain must have been a bottleneck. -/
theorem Opt.pay_mono (hx : E.Opt a t x) (hy : E.Opt a t y) (ha : a ∈ Box)
    (hle : x ≤ y) : E.u x ≤ E.u y := by
  intro i
  rcases (hle i).eq_or_lt with he|hl
  · exact E.own_mono (hx.box ha) (hy.box ha) hle i he
  by_contra! hn
  apply hx.improve ha i (hl.trans_le (hy.1.2 i))
  rw [hx.same_gain hy]
  exact (E.gain_le t y i).trans_lt (sub_lt_sub_right hn _)

def Greatest (E : Economy ι) (a t x : Vec ι) :=
  E.Opt a t x ∧ ∀ y, E.Opt a t y → y ≤ x

def floorSet (E : Economy ι) (a t : Vec ι) (r : ℝ) :=
  {y ∈ Icc 0 a | ∀ i, r ≤ E.u y i - t i}

theorem floor_iff (h : E.Opt a t x) :
    y ∈ E.floorSet a t (E.gain t x) ↔ E.Opt a t y := by
  constructor
  · rintro ⟨hy,hg⟩
    have hl : E.gain t x ≤ E.gain t y := (Finset.le_inf'_iff _ _).mpr fun i _ => hg i
    exact ⟨hy,fun _ hz => (show _ ≤ E.gain t x from h.2 hz).trans hl⟩
  intro hy
  exact ⟨hy.1,fun i => (h.same_gain hy).le.trans (E.gain_le t y i)⟩

theorem floor_compact (E : Economy ι) (ha : a ∈ Box) (t : Vec ι) (r : ℝ) :
    IsCompact (E.floorSet a t r) := by
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  have he : E.floorSet a t r = ⋂ i, {y ∈ Icc 0 a | r ≤ E.u y i - t i} := by
    ext z
    simp [floorSet,forall_and]
  apply isCompact_Icc.of_isClosed_subset _ (show E.floorSet a t r ⊆ Icc 0 a from fun _ h => h.1)
  rw [he]
  exact isClosed_iInter fun i => isClosed_Icc.isClosed_le continuousOn_const
    (((continuous_apply i).comp_continuousOn (E.cont.mono sub)).sub continuousOn_const)

omit [Nonempty ι] in
theorem floor_convex (E : Economy ι) (ha : a ∈ Box) (t : Vec ι) (r : ℝ) :
    Convex ℝ (E.floorSet a t r) := by
  have sub : Icc 0 a ⊆ Box := Icc_subset_Icc le_rfl ha.2
  intro y hy z hz p q hp hq he
  refine ⟨(convex_Icc _ _) hy.1 hz.1 hp hq he,fun i => ?_⟩
  have hu : p*E.u y i + q*E.u z i ≤ E.u (p • y + q • z) i :=
    (E.conc i).2 (sub hy.1) (sub hz.1) hp hq he
  linarith [mul_le_mul_of_nonneg_left (hy.2 i) hp,mul_le_mul_of_nonneg_left (hz.2 i) hq,
    congrArg (fun s => s * (t i + r)) he]

theorem tie_query (E : Economy ι) (ha : a ∈ Box) (h : E.Opt a t x) :
    ∃ z ∈ E.floorSet a t (E.gain t x), IsMaxOn mass (E.floorSet a t (E.gain t x)) z :=
  (E.floor_compact ha t _).exists_isMaxOn ⟨_,(floor_iff h).mpr h⟩ mass_cont.continuousOn

theorem greatest_of_tie (ha : a ∈ Box) (h : E.Opt a t x)
    (hy : y ∈ E.floorSet a t (E.gain t x))
    (hm : IsMaxOn mass (E.floorSet a t (E.gain t x)) y) :
    E.Greatest a t y := by
  have ho := (floor_iff h).mp hy
  refine ⟨ho,fun z hz => ?_⟩
  rcases hz.chain ho ha with hl|hl
  · exact hl
  exact (eq_of_le_of_not_lt hl fun hh => (mass_strict hh).not_ge (hm ((floor_iff h).mpr hz))).ge

def select (O : Oracle) (E : Economy ι) (a t : Vec ι) (ha : a ∈ Box) :
    {y // E.Greatest a t y} := by
  let x := maximize O E a t ha
  have hc := E.floor_convex ha t (E.gain t x.val)
  have ho : ConcaveOn ℝ (E.floorSet a t (E.gain t x.val)) mass := by
    refine ⟨hc,?_⟩
    intro y _ z _ r s _ _ _
    simp [mass,Finset.sum_add_distrib,Finset.mul_sum]
  let y := O.solve _ mass hc ho (E.tie_query ha x.prop)
  exact ⟨y.val,greatest_of_tie ha x.prop y.prop.1 y.prop.2⟩

theorem Greatest.box_pareto (h : E.Greatest a t x) (ha : a ∈ Box) :
    ∀ z ∈ Icc 0 a, ¬ E.u x < E.u z := by
  intro z hz hu
  have hz' : E.Opt a t z := (floor_iff h.1).mp
    ⟨hz,fun i => (E.gain_le _ _ i).trans (sub_le_sub (hu.le i) le_rfl)⟩
  exact hu.not_ge (hz'.pay_mono h.1 ha (h.2 z hz'))

theorem Greatest.full_iff (h : E.Greatest a t x) (ha : a ∈ Box) :
    E.Pareto x ↔ ∃ z, E.Opt a t z ∧ E.Pareto z := by
  refine ⟨fun hp => ⟨x,h.1,hp⟩,?_⟩
  rintro ⟨z,hz,hp⟩ y hy hu
  exact hp y hy (lt_of_le_of_lt (hz.pay_mono h.1 ha (h.2 z hz)) hu)

theorem Greatest.sign (h : E.Greatest a t x) (ha : a ∈ Box) (ht : E.u a ≤ t) :
    (∀ i, t i < E.u x i) ∨ E.u x ≤ t := by
  rcases lt_or_ge 0 (E.gain t x) with hp|hp
  · exact Or.inl (fun i => sub_pos.mp (gain_lt.mp hp i))
  exact Or.inr (lemma18 ha ht h.1 hp).1
end PublicGoods.Economy
