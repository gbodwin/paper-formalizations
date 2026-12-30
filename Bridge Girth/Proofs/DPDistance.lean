import DPTrim
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

/-- Every reachable demanded distance is a minimum. -/
def Defined (C : Costs V) (G D : List (V × V)) :=
  ∀ d∈D, ∀ l, Path G d.1 d.2 l → ∃ m, Min C G d.1 d.2 m

/-- The subgraph supplies a route no dearer than every given route, individually. -/
def Preserves (C : Costs V) (G H D : List (V × V)) :=
  ∀ d∈D, ∀ l, Path G d.1 d.2 l → ∃ m, Path H d.1 d.2 m ∧ C.le m l

theorem Stable.defined (s : Stable C G) (D : List (V × V)) : Defined C G D :=
  fun _ _ _ h => s.attain h

theorem Keeps.preserves (h : Keeps C G H D) (v : Defined C G D) :
    Preserves C G H D := by
  intro d i l a
  obtain ⟨u,j⟩ := v d i l a
  obtain ⟨m,k,w⟩ := h d i u j
  exact ⟨_,k,C.trans w (j.2 _ a)⟩

theorem Preserves.reachable (s : Preserves C G H D) (a : H ⊆ G) (i : d∈D) :
    (∃ l, Path G d.1 d.2 l) ↔ (∃ l, Path H d.1 d.2 l) := by
  constructor
  · rintro ⟨l,p⟩
    obtain ⟨m,q,_⟩ := s _ i l p
    exact ⟨_,q⟩
  rintro ⟨l,p⟩
  exact ⟨_,p.change (fun _ j => a (p.subset j))⟩

theorem Preserves.equal (s : Preserves C G H D) (a : H ⊆ G) (i : d∈D)
    (p : Min C G d.1 d.2 l) :
    ∃ m, Min C H d.1 d.2 m ∧ C.le l m ∧ C.le m l := by
  obtain ⟨m,q,t⟩ := s _ i _ p.1
  have best : ∀ u, Path H d.1 d.2 u → C.le l u :=
    fun _ h => p.2 _ (h.change (fun _ j => a (h.subset j)))
  exact ⟨_,⟨q,fun _ h => C.trans t (best _ h)⟩,best _ q,t⟩

theorem exactDistance (v : Defined C G D) (a : H ⊆ G) :
    Preserves C G H D ↔ ∀ d∈D, ∀ l, Min C G d.1 d.2 l →
      ∃ m, Min C H d.1 d.2 m ∧ C.le l m ∧ C.le m l := by
  refine ⟨fun s _ i _ p => s.equal a i p,fun h => Keeps.preserves ?_ v⟩
  intro d i l p
  obtain ⟨m,q,_,t⟩ := h d i l p
  exact ⟨_,q.1,t⟩

end Bridge.Clean.Distance
