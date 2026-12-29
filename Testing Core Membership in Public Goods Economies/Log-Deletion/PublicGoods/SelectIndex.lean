import PublicGoods.Calibrate
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Scale
variable {ι : Type} [Fintype ι] [Nonempty ι]

def lower (c : Vec ι) := {r : ℝ | ∀ i, r ≤ c i}

omit [Fintype ι] [Nonempty ι] in
theorem lower_convex (c : Vec ι) : Convex ℝ (lower c) := by
  intro x hx y hy a b ha hb he i
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq (by rw [← add_mul,he,one_mul])

theorem minimum_iff {c : Vec ι} {m : ℝ} :
    (m ∈ lower c ∧ IsMaxOn id (lower c) m) ↔ Minimum c m := by
  constructor
  · rintro ⟨h,hm⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    exact ⟨h,i,le_antisymm (h i) (hm (show c i ∈ lower c from
      fun j => hi j (Finset.mem_univ _)))⟩
  rintro ⟨h,i,he⟩
  exact ⟨h,fun _ hz => (hz i).trans he.ge⟩

def least (O : Oracle) (c : Vec ι) : {m // Minimum c m} := by
  have hc := lower_convex c
  have he : ∃ m ∈ lower c, IsMaxOn id (lower c) m := by
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    exact ⟨c i,minimum_iff.mpr ⟨fun j => hi j (Finset.mem_univ _),i,rfl⟩⟩
  let m := O.solve _ id hc ⟨hc,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩ he
  exact ⟨m.val,minimum_iff.mp m.prop⟩

/-- Two-variable LP selecting the smallest original label among minimizers.
No vertex selection convention or index scan is needed. -/
def labelSet (f c : Vec ι) (m : ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ ∀ j, p.1 ≤ f j + p.2*(c j-m)}

omit [Fintype ι] [Nonempty ι] in
theorem label_convex (f c : Vec ι) (m : ℝ) : Convex ℝ (labelSet f c m) := by
  intro p hp q hq a b ha hb he
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),fun i => ?_⟩
  simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hp.2 i) ha,mul_le_mul_of_nonneg_left (hq.2 i) hb,
    congrArg (fun t => t*f i) he]

theorem label_result (f : Vec ι) {c : Vec ι} {m : ℝ} (h : Minimum c m) :
    (∃ p ∈ labelSet f c m, IsMaxOn Prod.fst (labelSet f c m) p) ∧
    ∀ p ∈ labelSet f c m, IsMaxOn Prod.fst (labelSet f c m) p →
      ∃ i, p.1 = f i ∧ c i = m := by
  classical
  let T := Finset.univ.filter fun i => c i = m
  obtain ⟨j,hj⟩ := h.2
  have hT : T.Nonempty := ⟨j,by simp [T,hj]⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image T f hT
  have he : c i = m := (Finset.mem_filter.mp hi).2
  let g := fun j => (f i-f j)/(c j-m)
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  let r := max 0 (g l)
  have ha : (f i,r) ∈ labelSet f c m := by
    refine ⟨le_max_left _ _,fun k => ?_⟩
    change f i ≤ f k+r*(c k-m)
    rcases (h.1 k).eq_or_lt with hh|hh
    · simpa [hh] using hm k (by simp [T,hh])
    have hu : g k ≤ r := (hl k (Finset.mem_univ _)).trans (le_max_right _ _)
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ (sub_pos.mpr hh)).mp hu)
  have hb : IsMaxOn Prod.fst (labelSet f c m) (f i,r) := by
    intro p hp
    change p.1 ≤ f i
    simpa [he] using hp.2 i
  exact ⟨⟨_,ha,hb⟩,fun _ hp ho => ⟨i,le_antisymm (hb hp) (ho ha),he⟩⟩

def label (O : Oracle) (f : Vec ι) {c : Vec ι} {m : ℝ} (h : Minimum c m) :
    {r : ℝ // ∃ i, r = f i ∧ c i = m} := by
  have hc := label_convex f c m
  have ht := label_result f h
  let p := O.solve _ Prod.fst hc ⟨hc,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩ ht.1
  exact ⟨p.val.1,ht.2 _ p.prop.1 p.prop.2⟩
end PublicGoods.Scale
