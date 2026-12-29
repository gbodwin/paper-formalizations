import ArcSupport

namespace Better.Branch
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P A : Arcs V}

/-- If demanded distances in A are exact then shortest A-routes for
these demands are shortest in the full graph too. -/
theorem transfer {p : V × V} {n : ℕ} (le : A ⊆ arcs G)
    (pres : Preserves (arcs G) A P) (hp : p ∈ P)
    (r : Reach A p.1 p.2) (sh : Short A p.1 p.2 n) : Short (arcs G) p.1 p.2 n := by
  obtain ⟨l,⟨w⟩⟩ := r
  obtain ⟨m,b,⟨u⟩⟩ := pres p hp ⟨l,⟨w.mono le⟩⟩
  exact fun _ v => (sh u).trans (b v)

/-- Relative minimality suffices for the old splice argument. Rerouting
only uses arcs present in A, while offsets still use distances in G. -/
theorem support_labels (le : A ⊆ arcs G) (pres : Preserves (arcs G) A P)
    (irr : Irredundant G P A) :
    ∃ R : Routing (arcs G) A P, Nonempty ((e : ↥A) → Label R e) := by
  classical
  have into (p : Demand (arcs G) P) : Reach A p.val.1 p.val.2 := by
    obtain ⟨m,_,r⟩ := pres p.val p.property.1 p.property.2
    exact ⟨m,r⟩
  obtain ⟨B,sub,ok,R,⟨L⟩⟩ := labelled A P
  have eq : B = A := by
    refine Subset.antisymm sub (irr B sub ?_)
    intro p hp r
    have a := into ⟨p,hp,r⟩
    obtain ⟨n,sh,b⟩ := ok p hp a
    exact ⟨n,transfer le pres hp a sh,b⟩
  subst B
  let push (p : Demand (arcs G) P) : Demand A P := ⟨p.val,p.property.1,into p⟩
  let S : Routing (arcs G) A P := fun p =>
    ⟨(R (push p)).n,(R (push p)).w,transfer le pres p.property.1 (into p) (R (push p)).sh⟩
  refine ⟨S,⟨fun e => ?_⟩⟩
  let l := L e
  let d : Demand (arcs G) P :=
    ⟨l.d.val,l.d.property.1,_,⟨(R l.d).w.mono le⟩⟩
  exact ⟨d,l.i,l.lt,l.tail,l.head,l.force⟩
end Better.Branch
