import UniqueShortestPaths.Occurrences

/-! Compactness and the weak topology force finiteness of the face
index. It suffices to test subsets of one color's open face union.
No finiteness condition on the geometric edge index is required. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set
open scoped Classical
variable {J X : Type*} [TopologicalSpace X]

structure WeakFaces (F : J → C(Disk,X)) : Prop where
  noOverlap : ∀ i z j w, F i z = insideOf F j w → i = j ∧ z = includeDisk w
  weak : ∀ C ⊆ patch F, (∀ i, IsClosed (F i ⁻¹' C)) → IsClosed C

theorem WeakFaces.finite [CompactSpace X] {F : J → C(Disk,X)}
    (h : WeakFaces F) : Finite J := by
  let c : OpenDisk := ⟨0,Metric.mem_ball_self zero_lt_one⟩
  let f := fun i => insideOf F i c
  have hc (C : Set X) (hC : C ⊆ range f) : IsClosed C := by
    apply h.weak C
    · intro x hx
      obtain ⟨i,rfl⟩ := hC hx
      exact ⟨(i,includeDisk c),c.property,rfl⟩
    intro i
    have he : F i ⁻¹' C ⊆ {includeDisk c} := by
      intro z hz
      obtain ⟨j,hj⟩ := hC hz
      exact (h.noOverlap i z j c hj.symm).2
    exact (finite_singleton _ |>.subset he).isClosed
  have hs := hc _ Subset.rfl
  have hd : IsDiscrete (range f) :=
    isDiscrete_iff_forall_mem_exists_isClosed.mpr
      fun C hC => ⟨C,hc C hC,inter_eq_left.mpr hC⟩
  have hr := hs.isCompact.finite hd
  let _ := hr.fintype
  exact Finite.of_injective (fun i => (⟨f i,mem_range_self _⟩ : range f))
    fun i j e => (h.noOverlap i (includeDisk c) j c (congrArg Subtype.val e)).1

variable [Finite J] [T2Space X]

theorem weak_of_finite {F : J → C(Disk,X)}
    (hn : ∀ i z j w, F i z = insideOf F j w → i = j ∧ z = includeDisk w) :
    WeakFaces F := by
  refine ⟨hn,fun C hC h => ?_⟩
  have he : C = ⋃ i, F i '' (F i ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i,z⟩,_,rfl⟩ := hC hx
      exact mem_iUnion.mpr ⟨i,z,hx,rfl⟩
    intro hx
    obtain ⟨_,z,hz,rfl⟩ := mem_iUnion.mp hx
    exact hz
  rw [he]
  exact isClosed_iUnion_of_finite fun i => (F i).continuous.isClosedMap _ (h i)

end UniqueShortestPaths.Surface
