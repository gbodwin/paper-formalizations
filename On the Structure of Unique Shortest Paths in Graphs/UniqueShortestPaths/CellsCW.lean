import UniqueShortestPaths.Geometry

/-! The weak topology and closure finiteness in dimension two.
A CW presentation only asks for injective maps on disk interiors.
Openness of those interiors and both restricted weak-topology
tests used in the extraction theorem are consequences. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Metric Topology Pairing
open scoped Classical
variable {V E J K X : Type*} [TopologicalSpace X]

def Skeleton.graph (s : Skeleton V E X) := range s.vertex ∪ s.ordinary

theorem Skeleton.maps (s : Skeleton V E X) (e : E) (r : Segment) : s.edge e r ∈ s.graph := by
  obtain ⟨b,t,rfl⟩ := signed_full r
  rcases (show 0 ≤ t from unitInterval.nonneg').eq_or_lt with h|h
  · subst t
    exact .inl ⟨_,(s.bound _ _).symm⟩
  exact .inr (mem_iUnion.mpr ⟨e,_,(inner_signed _ _).mpr h,rfl⟩)

structure CWCells (s : Skeleton V E X) (H : K → C(Disk,X)) : Prop where
  injective : ∀ i, Function.Injective (insideOf H i)
  away : ∀ i z, insideOf H i z ∉ s.graph
  separate : ∀ i j z w, insideOf H i z = insideOf H j w → i = j
  closureFinite : ∀ i, ∃ (U : Set V) (B : Set E), U.Finite ∧ B.Finite ∧
    ∀ z : Disk, ‖z.val‖ = 1 → H i z ∈ s.vertex '' U ∪ ⋃ e ∈ B, range (s.edge e)
  weak : ∀ C : Set X, (∀ e, IsClosed (s.edge e ⁻¹' C)) →
    (∀ i, IsClosed (H i ⁻¹' C)) → IsClosed C

namespace CWCells
variable {s : Skeleton V E X} {H : K → C(Disk,X)}
  (h : CWCells s H)

include h

theorem rim (i : K) (z : Disk) (hz : ‖z.val‖ = 1) : H i z ∈ s.graph := by
  obtain ⟨_,_,_,_,hh⟩ := h.closureFinite i
  rcases hh z hz with ⟨v,_,he⟩|he
  · exact .inl ⟨v,he⟩
  obtain ⟨e,_,r,eq⟩ := mem_iUnion₂.mp he
  exact eq ▸ s.maps e r

theorem only {i j : K} {z : Disk} {x : OpenDisk} (he : H i z = insideOf H j x) :
    i = j ∧ z = includeDisk x := by
  rcases open_or_rim z with ⟨y,rfl⟩|hr
  · have eq := h.separate i j y x he
    subst j
    exact ⟨rfl,congrArg includeDisk (h.injective i he)⟩
  exact (h.away j x (he ▸ h.rim i z hr)).elim

theorem interiors : Interiors H := by
  refine ⟨fun i => IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((H i).continuous.comp (continuous_subtype_val.subtype_mk _)) (h.injective i) ?_,h.separate⟩
  intro A hA
  have hop : IsOpen (includeDisk '' A) := by
    have hh := isOpen_ball.isOpenMap_subtype_val A hA
    rw [show includeDisk '' A = Subtype.val ⁻¹' (Subtype.val '' A) by
      ext z
      exact ⟨by rintro ⟨x,hx,rfl⟩;exact ⟨x,hx,rfl⟩,
        by rintro ⟨x,hx,h⟩;exact ⟨x,hx,Subtype.ext h⟩⟩]
    exact hh.preimage continuous_subtype_val
  apply isClosed_compl_iff.mp
  apply h.weak
  · intro e
    rw [preimage_compl,show s.edge e ⁻¹' (insideOf H i '' A) = ∅ by
      apply eq_empty_of_forall_notMem
      rintro r ⟨x,_,eq⟩
      exact h.away i x (eq.symm ▸ s.maps e r),compl_empty]
    exact isClosed_univ
  intro j
  rw [preimage_compl]
  by_cases hi : j = i
  · subst j
    rw [show H i ⁻¹' (insideOf H i '' A) = includeDisk '' A by
      ext y
      exact ⟨by rintro ⟨x,hx,eq⟩;exact ⟨x,hx,(h.only eq.symm).2.symm⟩,
        by rintro ⟨x,hx,rfl⟩;exact ⟨x,hx,rfl⟩⟩]
    exact hop.isClosed_compl
  rw [show H j ⁻¹' (insideOf H i '' A) = ∅ by
    apply eq_empty_of_forall_notMem
    rintro r ⟨x,_,eq⟩
    exact hi (h.only eq.symm).1,compl_empty]
  exact isClosed_univ

theorem graphWeak [T2Space X] : s.Weak := by
  intro C hc he
  refine h.weak C he (fun i => ?_)
  obtain ⟨U,B,hu,hb,hsub⟩ := h.closureFinite i
  let R := (C ∩ (s.vertex '' U)) ∪ ⋃ e ∈ B, s.edge e '' (s.edge e ⁻¹' C)
  have hr : IsClosed R := ((hu.image s.vertex).subset inter_subset_right).isClosed.union
    (hb.isClosed_biUnion fun e _ => (s.edge e).continuous.isClosedMap _ (he e))
  have eq : H i ⁻¹' C = H i ⁻¹' R := by
    ext z
    constructor
    · intro hz
      rcases open_or_rim z with ⟨x,rfl⟩|h1
      · exact (h.away i x (hc hz)).elim
      rcases hsub z h1 with hv|hE
      · exact .inl ⟨hz,hv⟩
      obtain ⟨e,hm,r,hr⟩ := mem_iUnion₂.mp hE
      exact .inr (mem_iUnion₂.mpr ⟨e,hm,r,show s.edge e r ∈ C from hr.symm ▸
        (show H i z ∈ C from hz),hr⟩)
    rintro (hv|hE)
    · exact hv.1
    obtain ⟨e,_,r,hr,eq⟩ := mem_iUnion₂.mp hE
    exact show H i z ∈ C from eq ▸ (show s.edge e r ∈ C from hr)
  rw [eq]
  exact hr.preimage (H i).continuous

end CWCells
end UniqueShortestPaths.Surface
end

noncomputable section
namespace UniqueShortestPaths.Surface
open Set Metric Topology Pairing
open scoped Classical
variable {V E J X : Type*} [TopologicalSpace X]
  {s : Skeleton V E X} {F G : J → C(Disk,X)}

theorem split_region (s : Skeleton V E X) (F G : J → C(Disk,X)) (i : J ⊕ J) :
    region s F G (.inl i) = range (insideOf (Sum.elim F G) i) := by
  cases i <;> rfl

namespace CWCells
variable (h : CWCells s (Sum.elim F G))

include h

theorem weakFaces : WeakFaces F := by
  constructor
  · intro i z j w eq
    have he := h.only (i := .inl i) (j := .inl j) (z := z) (x := w) eq
    exact ⟨Sum.inl.inj he.1,he.2⟩
  intro C hC hf
  apply h.weak
  · intro e
    apply IsClosed.mk
    rw [show s.edge e ⁻¹' C = ∅ by
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨⟨i,z⟩,hz,eq⟩ := hC hr
      have he : insideOf (Sum.elim F G) (.inl i) ⟨z.val,hz⟩ = s.edge e r := eq
      exact h.away _ _ (he.symm ▸ s.maps e r),compl_empty]
    exact isOpen_univ
  rintro (i|i)
  · exact hf i
  rw [show (Sum.elim F G) (.inr i) ⁻¹' C = ∅ by
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨⟨j,z⟩,hz,eq⟩ := hC hr
    exact Sum.inr_ne_inl (h.only (i := .inr i) (j := .inl j) (z := r)
      (x := ⟨z.val,hz⟩) eq.symm).1]
  exact isClosed_empty

def toDecomposition (h : CWCells s (Sum.elim F G)) [CompactSpace X] [ConnectedSpace X] [T2Space X] [SecondCountableTopology X]
    (plane : Nonempty (ChartedSpace ℂ X))
    (cells : ∀ x, ∃! c, x ∈ region s F G c)
    (sides : ∀ e r, r ∈ innerSeg → TwoSides (patch F) (patch G) (s.edge e r))
    (close : J → E)
    (front : ∀ i, ∃ z, F i z ∈ s.edge (close i) '' innerSeg)
    (back : ∀ i, ∃ z, G i z ∈ s.edge (close i) '' innerSeg) :
    Decomposition J V E X where
  compact := inferInstance
  connected := inferInstance
  hausdorff := inferInstance
  countable := inferInstance
  plane := plane
  s := s
  F := F
  G := G
  cells := cells
  graphWeak := h.graphWeak
  faceWeak := h.weakFaces.weak
  colors := ⟨fun i => h.interiors.embedded (.inl i),fun i j z w he =>
    Sum.inl.inj (h.separate (.inl i) (.inl j) z w he)⟩
  grays := ⟨fun i => h.interiors.embedded (.inr i),fun i j z w he =>
    Sum.inr.inj (h.separate (.inr i) (.inr j) z w he)⟩
  leftRim := fun i => h.rim (.inl i)
  rightRim := fun i => h.rim (.inr i)
  sides := sides
  close := close
  colorful := front
  gray := back

end CWCells

theorem Decomposition.cw (d : Decomposition J V E X) :
    CWCells d.s (Sum.elim d.F d.G) := by
  let _ := d.hausdorff
  let _ := d.finite.1
  let _ := d.finite.2.1
  let _ := d.finite.2.2
  let H := Sum.elim d.F d.G
  have own (i : J ⊕ J) (z : OpenDisk) :
      insideOf H i z ∈ region d.s d.F d.G (.inl i) := by
    rw [split_region]
    exact ⟨z,rfl⟩
  constructor
  · rintro (i|i)
    · exact (d.colors.embedded i).injective
    exact (d.grays.embedded i).injective
  · exact fun i z => d.off (own i z)
  · intro i j z w h
    have he : insideOf H i z = insideOf H j w := h
    exact Sum.inl.inj ((d.cells _).unique (own i z) (he.symm ▸ own j w))
  · intro i
    refine ⟨univ,univ,finite_univ,finite_univ,fun z hz => ?_⟩
    have hm : H i z ∈ d.s.graph := by
      cases i with
      | inl i => exact d.leftRim i z hz
      | inr i => exact d.rightRim i z hz
    rcases hm with ⟨v,hv⟩|hm
    · exact .inl ⟨v,trivial,hv⟩
    obtain ⟨e,r,_,he⟩ := mem_iUnion.mp hm
    exact .inr (mem_iUnion₂.mpr ⟨e,trivial,r,he⟩)
  intro C he hf
  have eq : C = (C ∩ range d.s.vertex) ∪ (⋃ e, d.s.edge e '' (d.s.edge e ⁻¹' C)) ∪
      ⋃ i, H i '' (H i ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i|(e|v),hm,_⟩ := d.cells x
      · rw [split_region] at hm
        obtain ⟨z,rfl⟩ := hm
        exact .inr (mem_iUnion.mpr ⟨i,includeDisk z,hx,rfl⟩)
      · obtain ⟨z,_,rfl⟩ := hm
        exact .inl (.inr (mem_iUnion.mpr ⟨e,z,hx,rfl⟩))
      exact .inl (.inl ⟨hx,v,(show x = d.s.vertex v from hm).symm⟩)
    rintro ((hv|he)|hf)
    · exact hv.1
    · obtain ⟨_,_,h,rfl⟩ := mem_iUnion.mp he
      exact h
    obtain ⟨_,_,h,rfl⟩ := mem_iUnion.mp hf
    exact h
  rw [eq]
  exact (((finite_range _).subset inter_subset_right).isClosed.union
    (isClosed_iUnion_of_finite fun e => (d.s.edge e).continuous.isClosedMap _ (he e))).union
    (isClosed_iUnion_of_finite fun i => (H i).continuous.isClosedMap _ (hf i))

end UniqueShortestPaths.Surface
end
