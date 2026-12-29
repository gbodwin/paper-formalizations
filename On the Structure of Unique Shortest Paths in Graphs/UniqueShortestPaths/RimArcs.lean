import UniqueShortestPaths.Marking

/-! Explicit continuous arcs on each source circle. Each arm starts at
a corner and finishes at the midpoint. The gray traversal inverts the
counterclockwise cyclic order. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Topology Set Surface Surface.Polar
open scoped Classical unitInterval
variable {J V : Type*} {P Q : J → Path V} (b : Pairing P Q) [Finite J]

def position (d : Both P Q) (t : Bool) :=
  ((b.slots (owner d) (d,t)).mpr rfl).choose

theorem position_eq (d : Both P Q) (t : Bool) :
    b.flag (owner d) (b.position d t) = (d,t) :=
  ((b.slots (owner d) (d,t)).mpr rfl).choose_spec

def arm (d : Both P Q) (t : Bool) : C(I,Disk) :=
  ⟨fun u => loc (b.position d t) 1 (fraction (d,t) u),by
    have h : Continuous (fraction (d,t)) := by
      unfold fraction
      cases orientation (d,t) <;> simp <;> fun_prop
    exact (disk _).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk h))⟩

theorem arm_rim (d : Both P Q) (t : Bool) (r : I) : ‖(b.arm d t r).val‖ = 1 :=
  radius (b.position d t) 1 _

theorem arm_attach (d : Both P Q) (t : Bool) (r : I) :
    (b.face (owner d)).fill (b.arm d t r) = b.edge d (signed t r) := by
  change (b.face (owner d)).fill (loc (b.position d t) 1 (fraction (d,t) r)) = _
  rw [attach,position_eq]
  simp only [fraction]
  split <;> simp

theorem arm_join (d : Both P Q) : b.arm d false 1 = b.arm d true 1 := by
  cases d with
  | inl d =>
    have hk := (b.colorful_order _ _ d (b.position_eq (.inl d) false)).1
    have he := b.once _ (hk.trans (b.position_eq (.inl d) true).symm)
    simpa [arm,fraction,orientation,he] using loc_next (b.position (.inl d) false) 1
  | inr d =>
    have hk := (b.gray_order _ _ d (b.position_eq (.inr d) true)).1
    have he := b.once _ (hk.trans (b.position_eq (.inr d) false).symm)
    simpa [arm,fraction,orientation,he] using (loc_next (b.position (.inr d) true) 1).symm

theorem arm_sector (i : J ⊕ J) (k : b.Slot i) (u : I) (d : Both P Q) (t : Bool)
    (h : b.flag i k = (d,t)) :
    b.arm d t (fraction (d,t) u) = loc k 1 u := by
  have hi : owner d = i := (b.slots i (d,t)).mp ⟨k,h⟩
  subst i
  obtain rfl := b.once _ (h.trans (b.position_eq d t).symm)
  simp only [arm,ContinuousMap.coe_mk,fraction]
  split <;> simp

theorem arm_cover (i : J ⊕ J) (w : Disk) (hw : ‖w.val‖ = 1) :
    ∃ d t u, owner d = i ∧ b.arm d t u = w := by
  obtain ⟨k,r,u,_,rfl⟩ := full (n := b.scheme.degree 1 (homeFlag i)) w
  obtain rfl : r = 1 := Subtype.ext ((radius k r u).symm.trans hw)
  obtain ⟨d,t,h⟩ : ∃ d t, b.flag i k = (d,t) := ⟨_,_,rfl⟩
  exact ⟨d,t,_,(b.slots _ _).mp ⟨k,h⟩,b.arm_sector _ _ _ d t h⟩

end UniqueShortestPaths.Pairing
