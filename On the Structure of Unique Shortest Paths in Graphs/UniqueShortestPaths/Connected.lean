import UniqueShortestPaths.Flags

/-! Face orbits and connectedness of the actual topological space. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical
variable {J V : Type*} {P Q : J → Path V}

open Surface.Scheme
variable (b : Pairing P Q)

theorem stay (i : Axis) (h : i ≠ 0) (f : Flag P Q) :
    owner (b.adjacent i f).1 = owner f.1 := by
  rcases f with ⟨d,_|_⟩ <;> fin_cases i <;> first | exact (h rfl).elim | rfl | skip
  · rw [owner_end (b.adjacent _ _).1]
    simp [adjacent,owner]
  rw [owner_end d]
  simp [adjacent,owner]

@[simp] theorem home_owner (i : J ⊕ J) :
    owner (homeFlag (P := P) (Q := Q) i).1 = i := by
  cases i <;> simp [owner,homeFlag,base,foot_close]

theorem face_orbit (i : J ⊕ J) (f : Flag P Q) :
    b.scheme.Reach (around 0) (homeFlag i) f ↔ owner f.1 = i := by
  have h {x y : Flag P Q} (h : b.scheme.Reach (around 0) x y) : owner y.1 = owner x.1 := by
    induction h with
    | rel _ _ e =>
      obtain ⟨j,hj,rfl⟩ := e
      exact b.stay j (Finset.mem_erase.mp hj).1 _
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ik.trans ih
  refine ⟨fun e => (h e).trans (home_owner i),?_⟩
  intro e
  let A := b.scheme.Reach (around 0) (homeFlag i)
  have ha (j : Axis) (hj : j ≠ 0) (x : Flag P Q) : A x ↔ A (b.adjacent j x) := by
    have hs : b.scheme.Reach (around 0) x (b.adjacent j x) :=
      .rel _ _ ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩
    exact ⟨fun k => .trans _ _ _ k hs, fun k => .trans _ _ _ k (.symm _ _ hs)⟩
  apply (b.face_constant A (ha 1 (by decide)) (ha 2 (by decide)) f).mpr
  rw [e]
  exact .refl _

theorem global_constant (hc : b.Connected) (A : Flag P Q → Prop)
    (ha : ∀ i f, A f ↔ A (b.adjacent i f)) (f g : Flag P Q) (hf : A f) : A g := by
  let S : Set J := {i | A (homeFlag (.inl i))}
  have he (d : Both P Q) (t : Bool) :
      A (d,t) ↔ (owner d).elim id id ∈ S := by
    refine (b.face_constant A (ha 1) (ha 2) (d,t)).trans ?_
    change A (homeFlag (owner d)) ↔ _
    cases owner d with
    | inl => rfl
    | inr i => exact (ha 0 (homeFlag (.inl i))).symm
  have hS : b.Closed S := by
    intro s
    have h := (he (.inl (.inr s)) false).symm.trans
      ((ha 0 _).trans (he (.inr (.inr (b.matchSide s))) false))
    simpa [owner,base,foot_ordinary] using h
  exact (he g.1 g.2).mpr (hc S hS ⟨_,(he f.1 f.2).mp hf⟩ _)

theorem connected [Nonempty J] (hc : b.Connected) : ConnectedSpace b.scheme.Space := by
  let x : Flag P Q := homeFlag (.inl (Classical.arbitrary J))
  let t : Tri := Frame.tri 1 0 0
  refine connectedSpace_iff_clopen.mpr ⟨⟨b.scheme.put x t⟩,?_⟩
  intro S hs
  rcases S.eq_empty_or_nonempty with h|⟨z,hz⟩
  · exact .inl h
  right
  obtain ⟨f,u,rfl⟩ := b.scheme.cover z
  let A (g : Flag P Q) := ∀ v, b.scheme.put g v ∈ S
  have full (g : Flag P Q) (v : Tri) (h : b.scheme.put g v ∈ S) : A g := by
    have hh := (hs.preimage (b.scheme.put_cont g)).eq_univ ⟨v,h⟩
    intro w
    change w ∈ b.scheme.put g ⁻¹' S
    rw [hh]
    exact mem_univ _
  have ha (i : Axis) (g : Flag P Q) : A g ↔ A (b.adjacent i g) := by
    let a := Equiv.swap (0 : Axis) i
    let w := Frame.tri a 1 0
    have hw : w.val i = 0 := by simpa [a] using Frame.at0 a 1 0
    have h : b.scheme.put g w = b.scheme.put (b.adjacent i g) w := b.scheme.seam i g w hw
    exact ⟨fun k => full _ w (h ▸ k w),fun k => full _ w (h.symm ▸ k w)⟩
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨g,v,rfl⟩ := b.scheme.cover y
  exact b.global_constant hc A ha f g (full f u hz) v

end UniqueShortestPaths.Pairing
