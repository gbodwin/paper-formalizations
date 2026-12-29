import PublicGoods.Directional
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {a : Vec ι} {E : Economy ι}

def Up (E : Economy ι) (a : Vec ι) :=
  ∃ v w, Positive v ∧ Positive w ∧ Positive (E.du a v) ∧ Positive (- E.du a (-w))
def Middle (E : Economy ι) (a : Vec ι) :=
  ∃ v w, Positive v ∧ Positive w ∧ E.du a v ≤ 0 ∧ E.du a (-w) ≤ 0
def Down (E : Economy ι) (a : Vec ι) :=
  ∃ v w, Positive v ∧ Positive w ∧ Positive (- E.du a v) ∧ Positive (E.du a (-w))

theorem opposite (E : Economy ι) (ha : Inside a) (v : Vec ι) (i : ι) :
    E.du a v i + E.du a (-v) i ≤ 0 := by
  simpa [E.du_zero ha] using E.du_add ha v (-v) i

theorem down_coop (E : Economy ι) (ha : Inside a) :
    Cooperative (fun v => - E.du a (-v)) where
  zero := by simp [E.du_zero ha]
  cont := ((E.du_cont ha).comp continuous_neg).neg
  ext := by
    intro x y h i he
    exact neg_lt_neg ((E.du_coop ha).ext (neg_lt_neg h) i (by simp [he]))

theorem up_of_positive (ha : Inside a) {v : Vec ι} (hv : Positive v)
    (hu : Positive (E.du a v)) : E.Up a :=
  ⟨v,v,hv,hv,hu,fun i => by
    change 0 < - E.du a (-v) i
    linarith [E.opposite ha v i,hu i]⟩

theorem down_of_positive (ha : Inside a) {v : Vec ι} (hv : Positive v)
    (hu : Positive (E.du a (-v))) : E.Down a :=
  ⟨v,v,hv,hv,fun i => by
    change 0 < - E.du a v i
    linarith [E.opposite ha v i,hu i],hu⟩

theorem categories (E : Economy ι) (ha : Inside a) : E.Up a ∨ E.Middle a ∨ E.Down a := by
  by_cases h : ∃ v, Positive v ∧ Positive (E.du a v)
  · obtain ⟨_,hv,hu⟩ := h
    exact Or.inl (up_of_positive ha hv hu)
  have hu : ∃ v, Positive v ∧ E.du a v ≤ 0 := by
    rcases (E.du_coop ha).alternative with ⟨v,hv,hn⟩|hp|⟨v,hv,hz⟩
    · exact ⟨v,hv,fun i => (neg_pos.mp (hn i)).le⟩
    · exact (h hp).elim
    exact ⟨v,hv,hz.le⟩
  obtain ⟨v,hv,hvu⟩ := hu
  rcases (E.down_coop ha).alternative with ⟨w,hw,hn⟩|⟨w,hw,hp⟩|⟨w,hw,hz⟩
  · exact Or.inr (Or.inr (down_of_positive ha hw (fun i => by simpa using hn i)))
  · exact Or.inr (Or.inl ⟨v,w,hv,hw,hvu,fun i => (neg_pos.mp (hp i)).le⟩)
  exact Or.inr (Or.inl ⟨v,w,hv,hw,hvu,(neg_eq_zero.mp hz).le⟩)

variable [Nonempty ι]

theorem claim4 (ha : Inside a) {v w : Vec ι} (hv : Positive v) (hw : Positive w)
    (σ : Bool) (hp : 0 < E.du a (if σ then v else -v)) :
    ¬ E.du a (if σ then w else -w) ≤ 0 := by
  intro hn
  let z := if σ then v else -v
  let y := if σ then w else -w
  have h : ∃ r : ℝ, 0 < r ∧ z ≤ r • y ∧ ∃ i, z i = (r • y) i := by
    cases σ
    · obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
        (fun j => v j / w j) Finset.univ_nonempty
      refine ⟨v i / w i, div_pos (hv i) (hw i), fun j => ?_,i,?_⟩
      · simpa [z,y] using (le_div_iff₀ (hw j)).mp (hi j (Finset.mem_univ j))
      simp [z,y,div_mul_cancel₀ _ (hw i).ne']
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => v j / w j) Finset.univ_nonempty
    exact ⟨v i / w i,div_pos (hv i) (hw i),
      fun j => (div_le_iff₀ (hw j)).mp (hi j (Finset.mem_univ j)),i,
      (div_mul_cancel₀ _ (hw i).ne').symm⟩
  obtain ⟨r,hr,hl,i,he⟩ := h
  have hle : E.du a (r • y) ≤ 0 := by
    intro j
    rw [E.du_scale ha _ hr]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hn j)
  change 0 < E.du a z at hp
  rcases hl.eq_or_lt with h|h
  · exact hp.not_ge (h ▸ hle)
  exact ((hp.le i).trans_lt ((E.du_coop ha).ext h i he)).not_ge (hle i)

omit [Fintype ι] in
theorem positive_lt {v : Vec ι} (h : Positive v) : 0 < v := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun j => (h j).le,fun hn => (h i).not_ge (hn i)⟩

theorem lemma12 (E : Economy ι) (ha : Inside a) :
    (E.Up a ∨ E.Middle a ∨ E.Down a) ∧
    ¬ (E.Up a ∧ E.Middle a) ∧ ¬ (E.Up a ∧ E.Down a) ∧ ¬ (E.Middle a ∧ E.Down a) := by
  refine ⟨E.categories ha, ?_, ?_, ?_⟩
  · rintro ⟨⟨v,_,hv,_,hp,_⟩,⟨w,_,hw,_,hn,_⟩⟩
    exact claim4 (E := E) ha hv hw true (positive_lt hp) hn
  · rintro ⟨⟨v,_,hv,_,hp,_⟩,⟨w,_,hw,_,hn,_⟩⟩
    exact claim4 (E := E) ha hv hw true (positive_lt hp)
      (fun i => (neg_pos.mp (hn i)).le)
  rintro ⟨⟨_,w,_,hw,_,hn⟩,⟨_,v,_,hv,_,hp⟩⟩
  exact claim4 (E := E) ha hv hw false (positive_lt hp) hn

omit [Nonempty ι] in
theorem improvement (ha : Inside a) {v : Vec ι} (hp : Positive (E.du a v)) :
    ¬ E.WeakPareto a := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < (E.u (a+r • v) i - E.u a i)/r :=
    eventually_all.mpr fun i => (E.du_limit ha v i).eventually (lt_mem_nhds (hp i))
  obtain ⟨r,hr,hb,hl⟩ := (h.and ((ha.eventually v).and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ))))).exists
  intro hw
  apply hw _ hb
  intro i
  have hh := (lt_div_iff₀ (show 0 < r from hl)).mp (hr i)
  linarith

omit [Nonempty ι] in
theorem claim5 (ha : Inside a) {y : Vec ι}
    (hg : Positive (E.du a (y-a))) : E.Up a ∨ E.Down a := by
  by_cases h : y ≤ a
  · have hne : ∃ w, Positive w ∧ Positive (E.du a (-w)) := by
      have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < E.du a (-((a-y)+t • (1 : Vec ι))) i := by
        apply eventually_all.mpr
        intro i
        have ct : Continuous (fun t : ℝ => E.du a (-((a-y)+t • (1 : Vec ι))) i) :=
          (continuous_apply i).comp ((E.du_cont ha).comp
            (continuous_const.add (continuous_id'.smul continuous_const)).neg)
        exact ct.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using hg i))
      obtain ⟨r,hr,hp⟩ := (hc.and (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
      exact ⟨_,fun i => add_pos_of_nonneg_of_pos (sub_nonneg.mpr (h i))
        (by simpa using (show 0 < r from hp)),hr⟩
    obtain ⟨_,hw,hp⟩ := hne
    exact Or.inr (down_of_positive ha hw hp)
  let z := a ⊔ y
  have hz : a < z := lt_of_le_not_ge le_sup_left fun hl => h (le_sup_right.trans hl)
  have hu : Positive (E.du a (z-a)) := by
    intro i
    rcases le_or_gt (y i) (a i) with hi|hi
    · have he := (E.du_coop ha).ext (sub_pos.mpr hz) i
        (by simp [z,hi])
      rw [E.du_zero ha] at he
      exact he
    have hle : y-a ≤ z-a := sub_le_sub_right le_sup_right _
    rcases hle.eq_or_lt with he|he
    · exact he ▸ hg i
    exact (hg i).trans ((E.du_coop ha).ext he i (by simp [z,hi.le]))
  obtain ⟨_,hv,hp⟩ := (E.du_coop ha).make_positive (sub_nonneg.mpr hz.le) hu
  exact Or.inl (up_of_positive ha hv hp)

theorem lemma13 (E : Economy ι) (ha : Inside a) :
    E.Middle a ↔ E.Pareto a := by
  obtain ⟨h,hum,_,hmd⟩ := E.lemma12 ha
  constructor
  · intro hm
    apply interior_pareto ha.box (fun i => (ha i).2)
    intro y hy hg
    have hp : Positive (E.du a (y-a)) := fun i =>
      (sub_pos.mpr (hg i)).trans_le (E.du_upper ha hy i)
    rcases claim5 ha hp with hu|hd
    · exact hum ⟨hu,hm⟩
    exact hmd ⟨hm,hd⟩
  intro hp
  rcases h with ⟨_,_,_,_,hg,_⟩|hm|⟨_,_,_,_,_,hg⟩
  · exact (improvement ha hg hp.weak).elim
  · exact hm
  exact (improvement ha hg hp.weak).elim
end PublicGoods.Economy
