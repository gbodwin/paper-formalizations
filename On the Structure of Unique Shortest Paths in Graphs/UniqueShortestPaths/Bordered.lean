import UniqueShortestPaths.LocalSeam
import UniqueShortestPaths.OpenFaces
import UniqueShortestPaths.Germs

/-! The unnumbered boundary criterion, printed pp. 7–8.
Greg's correction forbids the colorful image only. The boundary may
be empty. The interior has oriented plane charts and boundary points
have half-plane neighborhoods. Shared edges are indexed by L, with
their inclusion in all edges E. We use the same weak topology and
local side tests as for closed surfaces. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing Polar Seam Orientation
open scoped Classical unitInterval
variable {J V E L X : Type*} [TopologicalSpace X]

def Skeleton.select (s : Skeleton V E X) (k : L ↪ E) : Skeleton V L X where
  vertex := s.vertex
  injective := s.injective
  edge l := s.edge (k l)
  pole l := s.pole (k l)
  bound l := s.bound (k l)
  interval l := s.interval (k l)
  distinct _ _ _ _ hr ht h := k.injective (s.distinct _ _ _ _ hr ht h)
  away l := s.away (k l)

theorem Skeleton.subset (s : Skeleton V E X) (k : L ↪ E) :
    (s.select k).ordinary ⊆ s.ordinary := by
  intro x hx
  obtain ⟨l,h⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨k l,h⟩

abbrev Upper := {z : ℂ // 0 ≤ z.im}

structure Bordered (J V E L X : Type*) [TopologicalSpace X] where
  compact : CompactSpace X
  connected : ConnectedSpace X
  hausdorff : T2Space X
  countable : SecondCountableTopology X
  boundary : Set X
  half : ∀ x ∈ boundary, ∃ f : OpenPartialHomeomorph X Upper, x ∈ f.source ∧
    ∀ y ∈ f.source, y ∈ boundary ↔ (f y).val.im = 0
  k : L ↪ E
  s : Skeleton V E X
  F : J → C(Disk,X)
  G : J → C(Disk,X)
  cells : ∀ x, ∃! c, x ∈ region s F G c
  graphWeak : s.Weak
  faceWeak : ∀ C ⊆ patch F, (∀ i, IsClosed (F i ⁻¹' C)) → IsClosed C
  colors : Interiors F
  grays : Interiors G
  leftRim : ∀ i z, ‖(z : Disk).val‖ = 1 → F i z ∈ range s.vertex ∪ s.ordinary
  rightRim : ∀ i z, ‖(z : Disk).val‖ = 1 → G i z ∈ range s.vertex ∪ (s.select k).ordinary
  interior : ∀ e r, r ∈ innerSeg → (s.edge e r ∉ boundary ↔ e ∈ range k)
  front : ∀ e r, r ∈ innerSeg → OneSide (patch F) (s.edge e r)
  back : ∀ l r, r ∈ innerSeg → OneSide (patch G) (s.edge (k l) r)
  close : J → L
  colorful : ∀ i, ∃ z, F i z ∈ s.edge (k (close i)) '' innerSeg
  gray : ∀ i, ∃ z, G i z ∈ s.edge (k (close i)) '' innerSeg

namespace Bordered
variable (d : Bordered J V E L X)
theorem off {x : X} {a : J ⊕ J} (h : x ∈ region d.s d.F d.G (.inl a)) :
    x ∉ range d.s.vertex ∪ d.s.ordinary := by
  rintro (⟨v,hv⟩|he)
  · exact Sum.inl_ne_inr ((d.cells x).unique h (y₂ := .inr (.inr v)) hv.symm)
  obtain ⟨e,he⟩ := mem_iUnion.mp he
  exact Sum.inl_ne_inr ((d.cells x).unique h (y₂ := .inr (.inl e)) he)

theorem left : Attached d.s d.F :=
  ⟨d.colors,d.leftRim,fun i z => d.off (a := .inl i) ⟨z,rfl⟩,
    fun e r hr => d.front e r hr⟩

theorem right : Attached (d.s.select d.k) d.G := by
  refine ⟨d.grays,d.rightRim,?_,d.back⟩
  intro i z h
  apply d.off (a := .inr i) (x := insideOf d.G i z) ⟨z,rfl⟩
  rcases h with h|h
  · exact .inl h
  exact .inr (d.s.subset d.k h)

theorem disjoint : Disjoint (patch d.F) (patch d.G) := by
  apply disjoint_left.mpr
  rintro x ⟨⟨i,z⟩,hz,he⟩ ⟨⟨j,w⟩,hw,hf⟩
  have hl : x ∈ region d.s d.F d.G (.inl (.inl i)) := ⟨⟨z.val,hz⟩,he⟩
  have hr : x ∈ region d.s d.F d.G (.inl (.inr j)) := ⟨⟨w.val,hw⟩,hf⟩
  exact Sum.inl_ne_inr (Sum.inl.inj ((d.cells x).unique hl hr))

theorem weak : WeakFaces d.F := by
  refine ⟨?_,d.faceWeak⟩
  intro i z j w h
  rcases open_or_rim z with ⟨u,rfl⟩|hr
  · have eq : i = j := d.colors.separate _ _ u w h
    subst j
    exact ⟨rfl,congrArg includeDisk ((d.colors.embedded i).injective h)⟩
  exact (d.left.off j w (h ▸ d.leftRim i z hr)).elim

include d in
theorem finite : Finite J ∧ Finite V ∧ Finite E := by
  let _ := d.compact
  let _ := d.hausdorff
  exact ⟨d.weak.finite,d.s.weak_finite d.graphWeak⟩

/-- Interior orientation tested locally on each face. -/
def Oriented :=
  ∃ A : Set (Chart X), Compatible A ∧
    (∀ x, x ∉ d.boundary ↔ ∃ e ∈ A, x ∈ e.source) ∧
    ∀ H ∈ ({d.F,d.G} : Set (J → C(Disk,X))), ∀ i,
      ∃ h : IsOpenEmbedding (insideOf H i), positive A (diskCoordinates h)

def Directed (P Q : J → Path V) :=
  d.Oriented ∧
    Nonempty (Words d.s d.F (d.k ∘ d.close) (fun _ => false) P) ∧
    Nonempty (Words (d.s.select d.k) d.G d.close (fun _ => true) Q)

theorem read (h : d.Oriented) : ∃ P Q, d.Directed P Q := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ := d.hausdorff
  let _ := d.finite.1
  let _ := d.finite.2.1
  let _ := d.finite.2.2
  let _ : Finite L := Finite.of_injective d.k d.k.injective
  have hf (i : J) : Nonempty (OnFace d.s d.F i) := ⟨⟨_,d.colorful i⟩⟩
  have hg (i : J) : Nonempty (OnFace (d.s.select d.k) d.G i) := ⟨⟨d.close i,d.gray i⟩⟩
  obtain ⟨P,hP⟩ := words_exist (fun i => Classical.choice (d.left.round i))
    (c := d.k ∘ d.close) d.colorful (fun _ => false)
  obtain ⟨Q,hQ⟩ := words_exist (fun i => Classical.choice (d.right.round i))
    (c := d.close) d.gray (fun _ => true)
  exact ⟨P,Q,h,hP,hQ⟩

theorem separate {i j : J} (x : Disk) (hx : ‖x.val‖ < 1) (y : Disk) :
    d.F i x ≠ d.G j y := by
  intro he
  let a : OpenDisk := ⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using hx⟩
  rcases open_or_rim y with ⟨b,rfl⟩|hy
  · exact disjoint_left.mp d.disjoint (show d.F i x ∈ patch d.F from ⟨(i,includeDisk a),a.property,rfl⟩)
      ⟨(j,includeDisk b),b.property,he.symm⟩
  apply d.left.off i a
  change d.F i x ∈ range d.s.vertex ∪ d.s.ordinary
  rw [he]
  rcases d.rightRim j y hy with h|h
  · exact .inl h
  exact .inr (d.s.subset d.k h)

theorem separate' {i j : J} (x : Disk) (hx : ‖x.val‖ < 1) (y : Disk) :
    d.G i x ≠ d.F j y := by
  intro he
  let a : OpenDisk := ⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using hx⟩
  rcases open_or_rim y with ⟨b,rfl⟩|hy
  · exact disjoint_left.mp d.disjoint.symm (show d.G i x ∈ patch d.G from ⟨(i,includeDisk a),a.property,rfl⟩)
      ⟨(j,includeDisk b),b.property,he.symm⟩
  exact d.off (a := .inr i) (x := d.G i x) ⟨a,rfl⟩ (he.symm ▸ d.leftRim j y hy)

theorem signs (ha : d.Oriented) {i j : J} (r : Round d.s d.F i)
    (t : Round (d.s.select d.k) d.G j) (a : OnFace d.s d.F i)
    (b : OnFace (d.s.select d.k) d.G j) (h : a.val = d.k b.val) :
    r.sign a = !(t.sign b) := by
  obtain ⟨A,hA,hc,hf⟩ := ha
  let B : Set (Chart X) := {e | positive A e}
  have hb : Compatible B := by
    intro e he f hg p hp
    obtain ⟨u,hu,hp₁,ha₁⟩ := (show positive A e from he) p hp.1
    obtain ⟨v,hv,hp₂,ha₂⟩ := (show positive A f from hg) p hp.2
    exact ha₁.trans ((show Orientation.At p u v from hA u hu v hv p ⟨hp₁,hp₂⟩).trans ha₂.symm)
  have cover (x) (hx : x ∈ innerSeg) : ∃ e ∈ B, d.s.edge (d.k b.val) x ∈ e.source := by
    obtain ⟨e,he,hx'⟩ := (hc _).mp ((d.interior _ _ hx).mpr ⟨b.val,rfl⟩)
    exact ⟨e,fun p hp => ⟨e,he,hp,hA e he e he p ⟨hp,hp⟩⟩,hx'⟩
  have chart (H) (hH : H ∈ ({d.F,d.G} : Set (J → C(Disk,X)))) (u : J) :
      DiskChart B (H u) := by
    obtain ⟨e,he⟩ := hf H hH u
    refine ⟨diskCoordinates e,he,fun z hz => ?_⟩
    let w : OpenDisk := ⟨z.val,by simpa only [Metric.mem_ball,dist_zero_right] using hz⟩
    rw [disk_source e]
    exact ⟨⟨w,rfl⟩,disk_value e w⟩
  have v : Visit d.s (d.k b.val) (d.F i) (r.sign a) := h ▸ r.visit a
  let w := t.visit b
  have w' : Visit d.s (d.k b.val) (d.G j) (t.sign b) :=
    ⟨w.z,w.hz,w.a,w.b,w.lt,w.g,w.mono,w.left,w.right,w.map,w.interior⟩
  have hn := opposite_local hb cover (chart d.F (by simp) i) (chart d.G (by simp) j)
    (d.left.unique i) (d.right.unique j) d.separate d.separate' v w'
  exact Bool.eq_not_of_ne hn

variable {P Q : J → Path V}

/-- The boundary arcs are exactly the unmatched colorful occurrences.
In particular an endpoint arc cannot be on the boundary. -/
theorem boundary_iff_unmatched (w : Words d.s d.F (d.k ∘ d.close) (fun _ => false) P)
    (z : Words (d.s.select d.k) d.G d.close (fun _ => true) Q)
    (x : Dart P) (r : Segment) (hr : r ∈ innerSeg) :
    d.s.edge (w.name x) r ∈ d.boundary ↔
      (∃ s, x = Sum.inr s) ∧ ¬ ∃ y, w.name x = d.k (z.name y) := by
  let _ := d.hausdorff
  let _ := d.finite.1
  have he := d.interior (w.name x) r hr
  constructor
  · intro hb
    have hn : w.name x ∉ range d.k := fun h => he.mpr h hb
    refine ⟨?_,?_⟩
    · cases x with
      | inl i => exact False.elim (hn ⟨d.close i,(w.close i).symm⟩)
      | inr s => exact ⟨s,rfl⟩
    rintro ⟨y,hy⟩
    exact hn ⟨_,hy.symm⟩
  rintro ⟨_,hn⟩
  by_contra h
  obtain ⟨l,hl⟩ := he.mp h
  obtain ⟨y,rfl⟩ := (z.bijective d.right).2 l
  exact hn ⟨y,hl.symm⟩

theorem extract (h : d.Directed P Q) : Nonempty (OpenPair P Q) := by
  let _ := d.hausdorff
  let _ := d.finite.1
  obtain ⟨ha,⟨w⟩,⟨z⟩⟩ := h
  refine OpenPair.extract (Equiv.ofBijective w.name (w.bijective d.left))
    (Function.Embedding.trans ⟨z.name,(z.bijective d.right).1⟩ d.k) ?_ ?_
  · intro i
    change w.name (.inl i) = d.k (z.name (.inl i))
    exact (w.close i).trans (congrArg d.k (z.close i).symm)
  intro x y hxy
  change w.name x = d.k (z.name y) at hxy
  have e := d.signs ha (w.round _) (z.round _) (w.positions x).2 (z.positions y).2 hxy
  rw [w.label,z.label,hxy]
  simp [Round.direction,e,Skeleton.select]

end Bordered

/-- Closed decompositions use every edge on both sides. No cap is
inserted and the two original face families are retained verbatim. -/
def Decomposition.bordered (d : Decomposition J V E X) : Bordered J V E E X where
  compact := d.compact
  connected := d.connected
  hausdorff := d.hausdorff
  countable := d.countable
  boundary := ∅
  half _ h := False.elim h
  k := Function.Embedding.refl E
  s := d.s
  F := d.F
  G := d.G
  cells := d.cells
  graphWeak := d.graphWeak
  faceWeak := d.faceWeak
  colors := d.colors
  grays := d.grays
  leftRim := d.leftRim
  rightRim := d.rightRim
  interior e _ _ := iff_of_true (fun h => h) ⟨e,rfl⟩
  front e r h := (d.sides e r h).germs.1
  back e r h := (d.sides e r h).germs.2
  close := d.close
  colorful := d.colorful
  gray := d.gray

theorem Decomposition.asBordered (d : Decomposition J V E X) {P Q : J → Path V}
    (h : d.Directed P Q) : d.bordered.Directed P Q := by
  obtain ⟨A,ha,hf⟩ := (local_iff_aligned d.colors d.grays).mpr h.1
  exact ⟨⟨A,ha.2,fun x => iff_of_true (fun a => a) (ha.1 x),hf⟩,h.2⟩

end UniqueShortestPaths.Surface
end

noncomputable section
namespace UniqueShortestPaths
open Set Surface
open scoped Classical
universe u v w
variable {I : Type u} {W : Type v}

/-- Author-approved correction to the unnumbered criterion on pp. 7–8.
Distinctness is checked before and after the map. Only the colorful
family is forbidden as a subsystem. -/
def AvoidsBordered (S : Set (Path W)) :=
  ∀ (J V E L X : Type w) [TopologicalSpace X] (P Q : J → Path V) (d : Bordered J V E L X),
    d.Directed P Q → range P ≠ range Q → ∀ f : V → W, imagePaths P f ≠ imagePaths Q f →
      ¬ Subsystem S (imagePaths P f)

variable [Fintype W] [Fintype I]

theorem avoids_bordered {S : Set (Path W)} (hs : SetStrong S) : AvoidsBordered.{v,w} S := by
  intro J V E L X _ P Q d h _ f hd
  let _ := d.finite.1
  let _ := Fintype.ofFinite J
  exact (d.extract h).some.colorful f hs hd

/-- The reverse direction uses a closed surface, which is allowed
because the boundary may be empty. -/
theorem bordered_criterion (R : I → Path W) :
    Strong R ↔ (∀ i, (R i).Simple) ∧ Consistent R ∧
      AvoidsBordered.{v,max u v} (range R) := by
  constructor
  · intro h
    exact ⟨(strong_regular h).1,(strong_regular h).2,avoids_bordered ((strong_range _).mpr h)⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,hd,hne,hsub⟩ := reverse_1_10 hs hc hn
  have h := g.ordered_surface
  let d := g.cells.asDecomposition h.1
  exact ha g.Faces g.Vertices (Dart g.P) (Dart g.P) g.Space _ _ d.bordered
    (d.asBordered (g.cells.recover h)) hd f hne (Subsystem.refl.subset hsub)

theorem positive_bordered (R : I → Path W) :
    (∃ (E : Set (Arc W)) (w : Vector W), (∀ e ∈ E, 0 < w e) ∧ Realizes R E w) ↔
      (∀ i, (R i).Simple) ∧ Consistent R ∧ AvoidsBordered.{v,max u v} (range R) := by
  rw [← bordered_criterion]
  constructor
  · rintro ⟨E,w,_,h⟩
    exact ⟨E,w,h⟩
  intro h
  obtain ⟨w,hw,hr⟩ := corollary_1_14 h
  exact ⟨univ,w,fun e _ => hw e,hr⟩

/-- Comparison with the original, symmetric closed criterion on the
simple consistent domain. This does not assert a surgery on a fixed board. -/
theorem bordered_iff_closed {R : I → Path W} (hs : ∀ i, (R i).Simple)
    (hc : Consistent R) :
    AvoidsBordered.{v,max u v} (range R) ↔ AvoidsDirectedSurfaces.{v,max u v} (range R) :=
  ⟨fun h => ((geometry_1_10 R).mp ((bordered_criterion R).mpr ⟨hs,hc,h⟩)).2.2,
   fun h => ((bordered_criterion R).mp ((geometry_1_10 R).mpr ⟨hs,hc,h⟩)).2.2⟩

end UniqueShortestPaths
end
