import PublicGoods.Paths
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {a x y b : Vec ι} {C : Set ι}

theorem Blocks.strict (h : E.Blocks a C b) (hx : x ∈ E.D a) (hle : b ≤ x) :
    ∀ i ∈ C, b i < x i := by
  intro i hi
  exact lt_of_le_of_ne (hle i) fun he =>
    (h.2.2.2 i hi).not_ge ((E.own_mono h.2.1 hx.1 hle i he).trans (hx.2 i))

theorem lemma11 (h : E.Blocks a C b) (p : JoinedIn (E.D a) x y) (hle : b ≤ x) :
    b < y := by
  let U := ⋂ i : C, {z : Vec ι | b i < z i}
  let V := ⋃ i : C, {z : Vec ι | z i < b i}
  have hu : IsOpen U := isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const (continuous_apply i.val))
  have hv : IsOpen V := isOpen_iUnion (fun i =>
    isOpen_lt (continuous_apply i.val) continuous_const)
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
    exact (show b i < z i from mem_iInter.mp hz i).asymm hi
  have hb : ∀ z ∈ Box, z ∉ V → b ≤ z := by
    intro z hz hnv i
    by_cases hi : i ∈ C
    · exact le_of_not_gt fun hl => hnv (mem_iUnion.mpr ⟨⟨i,hi⟩,hl⟩)
    exact (h.2.2.1 i hi).le.trans (hz.1 i)
  have hcov : E.D a ⊆ U ∪ V := by
    intro z hz
    by_cases hvz : z ∈ V
    · exact Or.inr hvz
    exact Or.inl (mem_iInter.mpr fun i => h.strict hz (hb z hz.1 hvz) i i.prop)
  have xu : x ∈ U := mem_iInter.mpr fun i => h.strict p.source_mem hle i i.prop
  have yu : y ∈ U := by
    obtain ⟨γ,hγ⟩ := p
    have hc := (isPreconnected_range γ.continuous)
    exact hc.subset_left_of_subset_union hu hv hd
      ((range_subset_iff.mpr hγ).trans hcov) ⟨x,⟨0,γ.source⟩,xu⟩ ⟨1,γ.target⟩
  obtain ⟨i,hi⟩ := h.1
  exact ⟨hb y p.target_mem.1 (disjoint_left.mp hd yu),
    fun hle' => (show b i < y i from mem_iInter.mp yu ⟨i,hi⟩).not_ge (hle' i)⟩

theorem core_of_path (ha : a ∈ Box) (hp : E.WeakPareto a) (p : JoinedIn (E.D a) a 0) :
    E.Core a := by
  intro C b h
  exact (lemma11 h p (lemma10 ha hp h).le).not_ge h.2.1.1

theorem theorem9_weak [Nonempty ι] (ha : a ∈ Box) :
    E.Core a ↔ E.WeakPareto a ∧ E.IR a ∧ IsPathConnected (E.D a) := by
  refine ⟨fun h => ⟨h.weak,h.ir,lemma26 h⟩, ?_⟩
  rintro ⟨hp,hi,hd⟩
  exact core_of_path ha hp (hd.joinedIn a ⟨ha,le_rfl⟩ 0 hi.zero)

theorem theorem9_reverse [Nonempty ι] (ha : a ∈ Box) (hp : E.Pareto a)
    (hi : E.IR a) (hd : IsPathConnected (E.D a)) : E.Core a :=
  (theorem9_weak ha).mpr ⟨hp.weak,hi,hd⟩
end PublicGoods.Economy
