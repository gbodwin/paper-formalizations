import UniqueShortestPaths.Cells

/-! Read the entire boundary of a face disk in angular order. Each sector
traverses one half-edge, from a corner to the midpoint or conversely. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

open scoped unitInterval
open Surface.Polar
variable (b : Pairing P Q) [Finite J]

abbrev Slot (i : J ⊕ J) := Fin (b.scheme.degree 1 (homeFlag i))

def flag (i : J ⊕ J) := b.scheme.chamber 1 (homeFlag i)

theorem slots (i : J ⊕ J) (f : Flag P Q) :
    (∃ k, b.flag i k = f) ↔ owner f.1 = i := by
  refine Iff.trans ?_ (b.face_orbit i f)
  constructor
  · rintro ⟨k,rfl⟩
    exact b.scheme.iterate_reach 1 _ k.val
  exact b.scheme.enumerate 1 _

omit [Finite J] in
theorem once (i : J ⊕ J) : Function.Injective (b.flag i) :=
  b.scheme.distinct 1 _

def fraction (f : Flag P Q) (u : I) := if orientation f then unitInterval.symm u else u

omit [Finite J] in
theorem rim_tri (f : Flag P Q) (u : I) :
    Frame.tri (b.scheme.order 1 f) 1 u = sidePt (fraction f u) := by
  change Frame.tri (if orientation f then (Equiv.swap (1 : Axis) 2).trans (1 : Frame) else (1 : Frame)) 1 u = _
  unfold fraction
  cases orientation f
  · rfl
  apply Frame.ext 1 <;> simp [Frame.tri,Frame.coords,sidePt,Equiv.swap_apply_def]

theorem attach (i : J ⊕ J) (k : b.Slot i) (u : I) :
    (b.face i).fill (loc k 1 u) =
    b.edge (b.flag i k).1 (signed (b.flag i k).2 (fraction (b.flag i k) u)) := by
  rw [face,Fan.fill_sector,edge_eq]
  change b.scheme.put (b.flag i k) (Frame.tri (b.scheme.order 1 (b.flag i k)) 1 u) = _
  rw [rim_tri]

def rim (i : J ⊕ J) := (b.face i).fill '' {z : Surface.Disk | ‖z.val‖ = 1}

theorem rim_iff (i : J ⊕ J) (z : b.scheme.Space) :
    z ∈ b.rim i ↔ ∃ d : Both P Q, owner d = i ∧ z ∈ range (b.edge d) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨k,r,u,_,rfl⟩ := full (n := b.scheme.degree 1 (homeFlag i)) w
    have hr : r = 1 := Subtype.ext ((radius k r u).symm.trans hw)
    subst r
    exact ⟨(b.flag i k).1,(b.slots _ _).mp ⟨k,rfl⟩,_,(b.attach _ _ _).symm⟩
  rintro ⟨d,hd,w,rfl⟩
  obtain ⟨t,r,rfl⟩ := signed_full w
  obtain ⟨k,hk⟩ := (b.slots i (d,t)).mpr hd
  let u := fraction (d,t) r
  refine ⟨loc k 1 u,radius k 1 u,?_⟩
  rw [attach,hk]
  simp only [u,fraction]
  split <;> simp

omit [Finite J] in
theorem spin_rule (f : Flag P Q) :
    b.scheme.spin 1 f = if orientation f then b.adjacent 1 f else b.adjacent 2 f := by
  change b.adjacent ((if orientation f then (Equiv.swap (1 : Axis) 2).trans (1 : Frame) else (1 : Frame)) 2) f = _
  cases orientation f <;> rfl

theorem successor (i : J ⊕ J) (k : b.Slot i) :
    b.flag i (advance k) =
    if orientation (b.flag i k) then b.adjacent 1 (b.flag i k) else b.adjacent 2 (b.flag i k) :=
  (b.scheme.next 1 (homeFlag i) k).trans (b.spin_rule _)

theorem colorful_order (i : J ⊕ J) (k : b.Slot i) (d : Dart P)
    (h : b.flag i k = (.inl d,false)) :
    b.flag i (advance k) = (.inl d,true) ∧
    b.flag i (advance (advance k)) = (.inl ((foot P).symm (tip P d)),false) := by
  have e : b.flag i (advance k) = (.inl d,true) := by rw [successor,h]; rfl
  exact ⟨e,by rw [successor,e]; rfl⟩

theorem gray_order (i : J ⊕ J) (k : b.Slot i) (d : Dart Q)
    (h : b.flag i k = (.inr d,true)) :
    b.flag i (advance k) = (.inr d,false) ∧
    b.flag i (advance (advance k)) = (.inr ((tip Q).symm (foot Q d)),true) := by
  have e : b.flag i (advance k) = (.inr d,false) := by rw [successor,h]; rfl
  exact ⟨e,by rw [successor,e]; rfl⟩

end UniqueShortestPaths.Pairing
