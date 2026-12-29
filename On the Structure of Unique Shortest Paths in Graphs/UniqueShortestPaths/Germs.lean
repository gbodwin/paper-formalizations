import UniqueShortestPaths.Geometry

/-! A directed decomposition may be specified in any oriented atlas.
At each point in a face one local check suffices. No chart of the given
atlas needs to cover an entire face or use its disk coordinates. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Metric Pairing Polar
open scoped Classical unitInterval
variable {X : Type*} [TopologicalSpace X]

theorem Deform.pull {Y : Type*} [TopologicalSpace Y] {f g : X → ℂ}
    (h : Deform f g) {k : Y → X} (hk : Continuous k) :
    Deform (f ∘ k) (g ∘ k) := by
  obtain ⟨hf,hg,⟨H⟩⟩ := h
  refine ⟨hf.comp hk,hg.comp hk,⟨{
    toFun := fun z => H (z.1,k z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (hk.comp continuous_snd))
    map_zero_left := fun x => H.apply_zero (k x)
    map_one_left := fun x => H.apply_one (k x)
    prop' := fun t x => H.prop t (k x) }⟩⟩

namespace Orientation
abbrev Chart (X : Type*) [TopologicalSpace X] := OpenPartialHomeomorph X ℂ
variable {A : Set (Chart X)} {p : X} {e f g : Chart X}

def At (p : X) (e f : Chart X) :=
  ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ e.source ∩ f.source ∧
    Deform (fun q : ↥(U \ {p}) => e q.val - e p)
      (fun q : ↥(U \ {p}) => f q.val - f p)

theorem At.symm (h : At p e f) : At p f e := by
  obtain ⟨U,ho,hp,hs,hd⟩ := h
  exact ⟨U,ho,hp,by rw [inter_comm]; exact hs,hd.symm⟩

theorem At.trans (h : At p e f) (k : At p f g) : At p e g := by
  obtain ⟨U,ho,hp,hs,hd⟩ := h
  obtain ⟨W,hw,hq,ht,hk⟩ := k
  let i : ↥((U ∩ W) \ {p}) → ↥(U \ {p}) := fun x => ⟨x.val,x.property.1.1,x.property.2⟩
  let j : ↥((U ∩ W) \ {p}) → ↥(W \ {p}) := fun x => ⟨x.val,x.property.1.2,x.property.2⟩
  exact ⟨_,ho.inter hw,⟨hp,hq⟩,fun _ a => ⟨(hs a.1).1,(ht a.2).2⟩,
    (hd.pull (k := i) (by unfold i; fun_prop)).trans (hk.pull (k := j) (by unfold j; fun_prop))⟩

def positive (A : Set (Chart X)) (e : Chart X) :=
  ∀ p ∈ e.source, ∃ f ∈ A, p ∈ f.source ∧ At p e f

theorem member (ha : OrientedAtlas A) (he : e ∈ A) : positive A e :=
  fun p hp => ⟨e,he,hp,ha.2 e he e he p ⟨hp,hp⟩⟩

theorem extend (ha : OrientedAtlas A) : OrientedAtlas {e | positive A e} := by
  constructor
  · intro p
    obtain ⟨e,he,hp⟩ := ha.1 p
    exact ⟨e,member ha he,hp⟩
  intro e he f hf p hp
  obtain ⟨a,h₁,hp₁,ha₁⟩ := (show positive A e from he) p hp.1
  obtain ⟨b,h₂,hp₂,ha₂⟩ := (show positive A f from hf) p hp.2
  exact ha₁.trans ((show At p a b from ha.2 a h₁ b h₂ p ⟨hp₁,hp₂⟩).trans ha₂.symm)

end Orientation
open Orientation
variable {J V E : Type*} {F G : J → C(Disk,X)}

local instance : Nonempty OpenDisk := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩

/-- Recover the disk coordinate chart from an open embedding. -/
def diskCoordinates {ι : OpenDisk → X} (h : IsOpenEmbedding ι) : Chart X :=
  (h.toOpenPartialHomeomorph _).symm.trans
    (IsOpenEmbedding.toOpenPartialHomeomorph (fun z : OpenDisk => z.val)
      isOpen_ball.isOpenEmbedding_subtypeVal)

theorem disk_source {ι : OpenDisk → X} (h : IsOpenEmbedding ι) :
    (diskCoordinates h).source = range ι := by simp [diskCoordinates]

theorem disk_value {ι : OpenDisk → X} (h : IsOpenEmbedding ι) (z : OpenDisk) :
    diskCoordinates h (ι z) = z.val :=
  congrArg Subtype.val (h.toOpenPartialHomeomorph_left_inv _ (x := z))

theorem Orientation.At.same_source {p : X} {e f g : Chart X} (h : At p e g)
    (hs : f.source = e.source) (ha : EqOn f e e.source) : At p f g := by
  obtain ⟨U,ho,hp,hu,hd⟩ := h
  refine ⟨U,ho,hp,by rw [hs]; exact hu,?_⟩
  have he : (fun q : ↥(U \ {p}) => f q.val - f p) =
      (fun q : ↥(U \ {p}) => e q.val - e p) := by
    funext q; rw [ha (hu q.property.1).1,ha (hu hp).1]
  rw [he]
  exact hd

/-- Test each face at each interior point in one chart of the given
atlas. No assumption of atlas membership for a disk is required. -/
def LocallyAligned (F G : J → C(Disk,X)) :=
  ∃ A, OrientedAtlas (X := X) A ∧ ∀ H ∈ ({F,G} : Set (J → C(Disk,X))),
    ∀ i, ∃ h : IsOpenEmbedding (insideOf H i), positive A (diskCoordinates h)

theorem local_iff_aligned (hF : Interiors F) (hG : Interiors G) :
    LocallyAligned F G ↔ Aligned F G := by
  constructor
  · rintro ⟨A,ha,h⟩
    refine ⟨_,Orientation.extend ha,fun H hH i => ?_⟩
    obtain ⟨he,hp⟩ := h H hH i
    exact ⟨_,hp,disk_source he,disk_value he⟩
  rintro ⟨A,ha,h⟩
  refine ⟨A,ha,fun H hH i => ?_⟩
  obtain ⟨e,he,hs,hv⟩ := h H hH i
  have hi : Interiors H := by
    simp only [mem_insert_iff,mem_singleton_iff] at hH
    rcases hH with rfl|rfl
    · exact hF
    exact hG
  let ho := hi.embedded i
  refine ⟨ho,?_⟩
  have hs' := (disk_source ho).trans hs.symm
  intro p hp
  rw [hs'] at hp
  refine ⟨e,he,hp,Orientation.At.same_source (e := e) (ha.2 e he e he p ⟨hp,hp⟩) hs' ?_⟩
  rw [hs]
  rintro _ ⟨z,rfl⟩
  rw [disk_value,hv]

theorem Decomposition.local_iff_directed (d : Decomposition J V E X) (P Q : J → Path V) :
    (LocallyAligned d.F d.G ∧
     Nonempty (Words d.s d.F d.close (fun _ => false) P) ∧
     Nonempty (Words d.s d.G d.close (fun _ => true) Q)) ↔ d.Directed P Q := by
  rw [local_iff_aligned d.left.interiors d.right.interiors]; rfl

end UniqueShortestPaths.Surface
end
