import UniqueShortestPaths.Extract

/-! Opposite local sides for the actual surface, at every interior
point of every edge, including the midpoint of the two half-edges. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set Surface.Polar
open scoped Classical unitInterval
variable {J V : Type*} {P Q : J → Path V}

def paintIndex (c : Bool) (i : J) : J ⊕ J := if c then .inr i else .inl i

theorem paint_inj (c : Bool) : Function.Injective (paintIndex (J := J) c) := by
  intro i j h
  cases c <;> simpa [paintIndex] using h

variable (b : Pairing P Q)

theorem same_dart {d e : Both P Q} (he : b.edgeId d = b.edgeId e)
    (hc : (owner d).isRight = (owner e).isRight) : d = e := by
  rcases d with d|d <;> rcases e with e|e <;> simp [edgeId,owner,base] at he hc ⊢
  · exact he
  exact he

theorem same_half {d : Both P Q} {t v : Bool} {r u : I} (hr : r.val < 1) (hu : u.val < 1)
    (he : signed t (fraction (d,t) r) = signed v (fraction (d,v) u)) :
    t = v ∧ r = u := by
  have e := congrArg (fun w : Segment => w.val) he
  rcases d with d|d <;> cases t <;> cases v <;>
    simp [signed,fraction,orientation] at e ⊢ <;>
    first | exact Subtype.ext (by linarith) | linarith [r.property.1,u.property.1]

variable [Finite J]

def family (c : Bool) (i : J) := (b.face (paintIndex c i)).fill

theorem off_face {d : Dart P} {z : Segment} (hz : z ∈ innerSeg) (i : J ⊕ J)
    (y : OpenDisk) : (b.face i).interior y ≠ b.edge (.inl d) z := by
  intro he
  have h := (b.partition (b.edge (.inl d) z)).unique
    (y₁ := Sum.inl i) (y₂ := .inr (.inl d)) ⟨y,he⟩ ⟨z,hz,rfl⟩
  cases h

theorem on_rim {i : J ⊕ J} {d : Dart P} {z : Segment} (hz : z ∈ innerSeg) {w : Disk}
    (he : (b.face i).fill w = b.edge (.inl d) z) : ‖w.val‖ = 1 := by
  have h : ‖w.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using w.property
  refine h.eq_or_lt.resolve_right fun hw => ?_
  exact b.off_face hz i ⟨w.val,by rw [Metric.mem_ball,dist_zero_right]; exact hw⟩ he

theorem locate {i : J ⊕ J} {d : Dart P} {z : Segment} (hz : z ∈ innerSeg) {w : Disk}
    (he : (b.face i).fill w = b.edge (.inl d) z) :
    ∃ (k : b.Slot i) (u : I), u.val < 1 ∧ loc k 1 u = w ∧
      b.edgeId (b.flag i k).1 = d ∧
      signed (b.flag i k).2 (fraction (b.flag i k) u) = z := by
  obtain ⟨k,r,u,hu,rfl⟩ := full (n := b.scheme.degree 1 (homeFlag i)) w
  obtain rfl : r = 1 := Subtype.ext ((radius k r u).symm.trans (b.on_rim hz he))
  rw [attach] at he
  have h := b.edge_unique hz he.symm
  exact ⟨k,u,hu,rfl,h.1.symm,h.2.symm⟩

theorem unique_side (c : Bool) (d : Dart P) {z : Segment} (hz : z ∈ innerSeg) :
    ∃! p, fillAll (b.family c) p = b.edge (.inl d) z := by
  have ex : ∃ p, fillAll (b.family c) p = b.edge (.inl d) z := by
    cases c
    · have h := (b.rim_iff (owner (.inl d)) (b.edge (.inl d) z)).mpr
        ⟨.inl d,rfl,z,rfl⟩
      obtain ⟨w,_,hw⟩ := h
      exact ⟨((foot P d).1,w),hw⟩
    have h := (b.rim_iff (owner (.inr (b.glue d))) (b.edge (.inl d) z)).mpr
      ⟨.inr (b.glue d),rfl,z,by rw [← opposite_edge]⟩
    obtain ⟨w,_,hw⟩ := h
    exact ⟨((foot Q (b.glue d)).1,w),hw⟩
  obtain ⟨⟨j,w⟩,hw⟩ := ex
  refine ⟨(j,w),hw,?_⟩
  rintro ⟨i,y⟩ hy
  obtain ⟨k,r,hr,rfl,hk,er⟩ := b.locate (i := paintIndex c i) (w := y) hz hy
  obtain ⟨l,u,hu,rfl,hl,eu⟩ := b.locate (i := paintIndex c j) (w := w) hz hw
  have hi := (b.slots _ _).mp (show ∃ t, b.flag (paintIndex c i) t =
    b.flag (paintIndex c i) k from ⟨k,rfl⟩)
  have hj := (b.slots _ _).mp (show ∃ t, b.flag (paintIndex c j) t =
    b.flag (paintIndex c j) l from ⟨l,rfl⟩)
  have hd := b.same_dart (hk.trans hl.symm) (by rw [hi,hj]; cases c <;> rfl)
  obtain rfl := paint_inj c (hi.symm.trans ((congrArg owner hd).trans hj))
  have he := er.trans eu.symm
  have aux {f g : Flag P Q} (h : f.1 = g.1)
      (e : signed f.2 (fraction f r) = signed g.2 (fraction g u)) :
      f = g ∧ r = u := by
    rcases f with ⟨a,t⟩
    rcases g with ⟨a',v⟩
    obtain rfl : a = a' := h
    obtain ⟨rfl,rfl⟩ := same_half (d := a) (t := t) (v := v) hr hu e
    exact ⟨rfl,rfl⟩
  obtain ⟨e,rfl⟩ := aux hd he
  obtain rfl := b.once _ e
  rfl


theorem face_fiber {i j : J ⊕ J} {z : Disk} {w : OpenDisk}
    (h : (b.face i).fill z = (b.face j).interior w) :
    i = j ∧ z = includeDisk w := by
  have hz : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
  rcases hz.eq_or_lt with hz|hz
  · obtain ⟨d,_,y,he⟩ := (b.rim_iff i _).mp ⟨z,hz,h⟩
    obtain ⟨t,u,rfl⟩ := signed_full y
    rw [edge_eq] at he
    have e := (b.face_iff j (d,t) (sidePt u)).mp ⟨w,he.symm⟩
    rw [side_zero] at e
    exact (lt_irrefl _ e.1).elim
  have e := (b.partition ((b.face j).interior w)).unique
    (show (b.face j).interior w ∈ b.cell (.inl i) from
      ⟨⟨z.val,by rw [Metric.mem_ball,dist_zero_right]; exact hz⟩,h⟩)
    (show (b.face j).interior w ∈ b.cell (.inl j) from ⟨w,rfl⟩)
  obtain rfl := Sum.inl.inj e
  exact ⟨rfl,(b.scheme.unique 1 (homeFlag i) w z h.symm).symm⟩

theorem disk_interiors (c : Bool) : Interiors (b.family c) where
  embedded i := b.face_embed (paintIndex c i)
  separate i j z w h := paint_inj c
    (b.face_fiber (i := paintIndex c i) (j := paintIndex c j)
      (z := includeDisk z) (w := w) h).1

theorem disk_weak (c : Bool) : WeakFaces (b.family c) := by
  apply weak_of_finite
  intro i z j w h
  obtain ⟨hi,hz⟩ := b.face_fiber (i := paintIndex c i) (j := paintIndex c j)
    (z := z) (w := w) h
  exact ⟨paint_inj c hi,hz⟩

variable [TopologicalSpace J] [DiscreteTopology J]

theorem colored_side (c : Bool) (d : Dart P) {z : Segment} (hz : z ∈ innerSeg) :
    OneSide (patch (b.family c)) (b.edge (.inl d) z) := by
  obtain ⟨p,hp,hu⟩ := b.unique_side c d hz
  rw [← hp]
  exact (disk_patches p).image (fillAll_cont _) (fun q hq => hu q (hq.trans hp))

end UniqueShortestPaths.Pairing
