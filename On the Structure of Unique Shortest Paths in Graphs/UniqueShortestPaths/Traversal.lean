import UniqueShortestPaths.Induced

/-! From closed disk attachments and the partition into cells to
common induced directions. There are no boundary parameters or
orientation signs in the geometric input. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing Polar Seam
open scoped Classical Real unitInterval
variable {V E J X : Type*} [TopologicalSpace X]

/-- One family of closed characteristic disks of a single color. -/
structure Attached (s : Skeleton V E X) (F : J → C(Disk,X)) : Prop where
  interiors : Interiors F
  rim : ∀ i z, ‖(z : Disk).val‖ = 1 → F i z ∈ range s.vertex ∪ s.ordinary
  off : ∀ i z, insideOf F i z ∉ range s.vertex ∪ s.ordinary
  side : ∀ e, ∀ r ∈ innerSeg, OneSide (patch F) (s.edge e r)

variable {s : Skeleton V E X} {F G : J → C(Disk,X)}

theorem open_or_rim (d : Disk) : (∃ z : OpenDisk, d = includeDisk z) ∨ ‖d.val‖ = 1 := by
  have h : ‖d.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using d.property
  exact h.lt_or_eq.imp (fun hl => ⟨⟨d.val,by simpa only [Metric.mem_ball,dist_zero_right] using hl⟩,rfl⟩) id

theorem Attached.attaches (p : Attached s F) : Attaches s F :=
  ⟨p.rim,fun i z h => p.off i z (.inr h)⟩

theorem Attached.unique (p : Attached s F) (i : J) : NoOther (F i) := by
  intro x hx y h
  let a : OpenDisk := ⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using hx⟩
  rcases open_or_rim y with ⟨b,rfl⟩|hy
  · exact congrArg includeDisk (show b = a from (p.interiors.embedded i).injective h)
  exact (p.off i a (show F i x ∈ _ from h ▸ p.rim i y hy)).elim

theorem Attached.apart (p : Attached s F) (q : Attached s G) (h : Disjoint (patch F) (patch G))
    (i j : J) (x : Disk) (hx : ‖x.val‖ < 1) (y : Disk) : F i x ≠ G j y := by
  intro he
  let a : OpenDisk := ⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using hx⟩
  rcases open_or_rim y with ⟨b,rfl⟩|hy
  · exact disjoint_left.mp h (show F i x ∈ patch F from ⟨(i,includeDisk a),a.property,rfl⟩)
      ⟨(j,includeDisk b),b.property,he.symm⟩
  exact p.off i a (show F i x ∈ _ from he.symm ▸ q.rim j y hy)

/-- Same atlas clause as in Cellulation.Directed. No conditions on
induced arrows are included. -/
def Aligned (F G : J → C(Disk,X)) :=
  ∃ A, OrientedAtlas (X := X) A ∧ ∀ H ∈ ({F,G} : Set (J → C(Disk,X))),
    ∀ i, ∃ e ∈ A, e.source = range (insideOf H i) ∧
      ∀ z, e (insideOf H i z) = z.val

theorem induced {i j : J} {e : E} {b c : Bool} (p : Attached s F) (q : Attached s G)
    (hd : Disjoint (patch F) (patch G)) (ha : Aligned F G)
    (v : Visit s e (F i) b) (w : Visit s e (G j) c) : b = !c := by
  obtain ⟨A,hA,h⟩ := ha
  have chart (H) (hH : H ∈ ({F,G} : Set (J → C(Disk,X)))) (u : J) : DiskChart A (H u) := by
    obtain ⟨f,hf,he,hv⟩ := h H hH u
    refine ⟨f,hf,fun z hz => ?_⟩
    let d : OpenDisk := ⟨z.val,by simpa only [Metric.mem_ball,dist_zero_right] using hz⟩
    exact ⟨he.symm ▸ (show H u z ∈ range (insideOf H u) from ⟨d,rfl⟩),hv d⟩
  have hn := opposite hA (chart F (by simp) i) (chart G (by simp) j)
    (p.unique i) (q.unique j) (p.apart q hd i j) (q.apart p hd.symm j i) v w
  cases b <;> cases c <;> simp_all

structure Round (s : Skeleton V E X) (F : J → C(Disk,X)) (i : J) where
  n : ℕ
  nz : NeZero n
  k : Fin n ≃ OnFace s F i
  z : Disk
  hz : ‖z.val‖ = 1
  pieces : ArcFamily (OnFace s F i) ((F i).comp (pointAt z hz)) s.vertex
  ordered : StrictMono (pieces.a ∘ k)
  g : OnFace s F i → C(ℝ,Segment)
  sign : OnFace s F i → Bool
  next : ∀ j, s.pole (k j).val (!(sign (k j))) =
    s.pole (k (@advance n nz j)).val (sign (k (@advance n nz j)))
  traverse : ∀ d, (Monotone (g d) ∨ Antitone (g d)) ∧
    g d (pieces.a d) = signed (sign d) 0 ∧ g d (pieces.b d) = signed (!(sign d)) 0 ∧
    (∀ u ∈ Icc (pieces.a d) (pieces.b d), F i (pointAt z hz u) = s.edge d.val (g d u)) ∧
    (fun u => (i,pointAt z hz u)) '' Ioo (pieces.a d) (pieces.b d) =
      fillAll F ⁻¹' (s.edge d.val '' innerSeg)

def Round.visit {i : J} (r : Round s F i) (d : OnFace s F i) :
    Visit s d.val (F i) (r.sign d) :=
  ⟨r.z,r.hz,r.pieces.a d,r.pieces.b d,r.pieces.lt d,r.g d,(r.traverse d).1,
    (r.traverse d).2.1,(r.traverse d).2.2.1,(r.traverse d).2.2.2.1,
    fun t ht => by
      change (i,pointAt r.z r.hz t) ∈ fillAll F ⁻¹' (s.edge d.val '' innerSeg)
      rw [← (r.traverse d).2.2.2.2]
      exact ⟨t,ht,rfl⟩⟩

theorem round_sign {i j : J} (p : Attached s F) (q : Attached s G)
    (hd : Disjoint (patch F) (patch G)) (ha : Aligned F G)
    (r : Round s F i) (t : Round s G j) (d : OnFace s F i) (e : OnFace s G j)
    (h : d.val = e.val) : r.sign d = !(t.sign e) := by
  have w := t.visit e
  have w' : Visit s d.val (G j) (t.sign e) := h.symm ▸ w
  exact induced p q hd ha (r.visit d) w'

variable [TopologicalSpace J] [DiscreteTopology J] [Finite J] [Finite E] [Finite V] [T2Space X]

theorem Attached.round (p : Attached s F) (i : J) [Nonempty (OnFace s F i)] :
    Nonempty (Round s F i) := by
  obtain ⟨n,nz,k,z,hz,a,g,t,ho,hn,ht⟩ := cycle_reading p.interiors p.attaches p.side i
  exact ⟨⟨n,nz,k,z,hz,a,ho,g,t,hn,ht⟩⟩

end UniqueShortestPaths.Surface
end

/-! The two face families are indexed by the perfect matching of
closing edges. The tests of weak topology are restricted to the
graph and to subsets of the colorful interiors respectively. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing
open scoped Classical
variable {V E J X : Type*} [TopologicalSpace X]

structure Decomposition (J V E X : Type*) [TopologicalSpace X] where
  compact : CompactSpace X
  connected : ConnectedSpace X
  hausdorff : T2Space X
  countable : SecondCountableTopology X
  plane : Nonempty (ChartedSpace ℂ X)
  s : Skeleton V E X
  F : J → C(Disk,X)
  G : J → C(Disk,X)
  cells : ∀ x, ∃! c, x ∈ region s F G c
  graphWeak : s.Weak
  faceWeak : ∀ C ⊆ patch F, (∀ i, IsClosed (F i ⁻¹' C)) → IsClosed C
  colors : Interiors F
  grays : Interiors G
  leftRim : ∀ i z, ‖(z : Disk).val‖ = 1 → F i z ∈ range s.vertex ∪ s.ordinary
  rightRim : ∀ i z, ‖(z : Disk).val‖ = 1 → G i z ∈ range s.vertex ∪ s.ordinary
  sides : ∀ e r, r ∈ innerSeg → TwoSides (patch F) (patch G) (s.edge e r)
  close : J → E
  colorful : ∀ i, ∃ z, F i z ∈ s.edge (close i) '' innerSeg
  gray : ∀ i, ∃ z, G i z ∈ s.edge (close i) '' innerSeg

namespace Decomposition
variable (d : Decomposition J V E X)

theorem off {x : X} {a : J ⊕ J} (h : x ∈ region d.s d.F d.G (.inl a)) :
    x ∉ range d.s.vertex ∪ d.s.ordinary := by
  rintro (⟨v,hv⟩|he)
  · exact Sum.inl_ne_inr ((d.cells x).unique h (y₂ := .inr (.inr v)) hv.symm)
  obtain ⟨e,he⟩ := mem_iUnion.mp he
  exact Sum.inl_ne_inr ((d.cells x).unique h (y₂ := .inr (.inl e)) he)

theorem left : Attached d.s d.F :=
  ⟨d.colors,d.leftRim,fun i z => d.off (a := .inl i) ⟨z,rfl⟩,
    fun e r hr => (d.sides e r hr).germs.1⟩

theorem right : Attached d.s d.G :=
  ⟨d.grays,d.rightRim,fun i z => d.off (a := .inr i) ⟨z,rfl⟩,
    fun e r hr => (d.sides e r hr).germs.2⟩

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

theorem extract :
    ∃ (r : ∀ i, Round d.s d.F i) (t : ∀ j, Round d.s d.G j),
      Aligned d.F d.G → ∀ i j (a : OnFace d.s d.F i) (b : OnFace d.s d.G j),
      a.val = b.val → (r i).sign a = !((t j).sign b) := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ := d.hausdorff
  let _ := d.finite.1
  let _ := d.finite.2.1
  let _ := d.finite.2.2
  have hf (i : J) : Nonempty (OnFace d.s d.F i) := ⟨⟨d.close i,d.colorful i⟩⟩
  have hg (i : J) : Nonempty (OnFace d.s d.G i) := ⟨⟨d.close i,d.gray i⟩⟩
  let r := fun i => Classical.choice (d.left.round i)
  let t := fun i => Classical.choice (d.right.round i)
  exact ⟨r,t,fun h i j => round_sign d.left d.right d.disjoint h (r i) (t j)⟩

end Decomposition
end UniqueShortestPaths.Surface
end
