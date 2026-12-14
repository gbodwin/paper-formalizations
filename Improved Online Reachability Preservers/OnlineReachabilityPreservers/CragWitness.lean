import OnlineReachabilityPreservers.CragPeak
import OnlineReachabilityPreservers.ButtressResistant

/-! Eleven incidences in the linear source. The maximum is taken
before any peeling, masking, splitting or other selection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crag
open Finset Detour LastArc HalfCrossing NarrowBudget AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a b c d e : Fin p} {x y z t v m : Fin n}

open scoped Classical

def Top (src : Fin p → List (Fin n)) (x y z : Fin n) (a j : Fin p) :=
  Peak src x y z a j ∧ ∀ ⦃t b c⦄, Peak src x y t b c →
    j = c ∧ (src j).idxOf t ≤ (src j).idxOf z

theorem unique (one : Unique src) (s : Top src x y z a j) (u : Top src x y t b c) :
    j = c ∧ a = b ∧ z = t := by
  obtain ⟨rfl,h⟩ := s.2 u.1
  have k := (u.2 s.1).2
  have same : z = t := by
    by_contra ne
    rcases listBefore_total (paths := src) s.1.right.2.1 u.1.right.2.1 ne with l|l
    · exact l.2.2.not_ge h
    exact l.2.2.not_ge k
  subst t
  refine ⟨rfl,?_,rfl⟩
  by_contra ne
  exact listBefore_ne s.1.left (one ne s.1.left.1 u.1.left.1 s.1.left.2.1 u.1.left.2.1)

def footprint (i j a d e : Fin p) (x y z v m : Fin n) : Finset (Fin p × Fin n) :=
  {(i,x),(i,y),(j,y),(j,z),(a,x),(a,z),(d,z),(d,v),(e,v),(e,m),(a,m)}

noncomputable def edges (src : Fin p → List (Fin n)) :=
  univ.filter fun F : Finset (Fin p × Fin n) => ∃ i j a d e x y z v m,
    Rising src i j a x y z ∧ Top src x y z a j ∧ Back src x z a j v m d e ∧
    F = footprint i j a d e x y z v m

theorem nonempty : ∅ ∉ edges src := by
  intro h
  obtain ⟨i,j,a,d,e,x,y,z,v,m,_,_,_,eq⟩ := (mem_filter.mp h).2
  have mem : (i,x) ∈ footprint i j a d e x y z v m := by simp [footprint]
  exact notMem_empty _ (eq.symm ▸ mem)

theorem Back.lift (ss : ∀ i, (src i).Nodup) (sub : ∀ i, (rows i).Sublist (src i))
    (R : Back rows x z a j v m d e) : Back src x z a j v m d e :=
  ⟨listBefore_of_sublist (ss d) (sub d) R.first,listBefore_of_sublist (ss e) (sub e) R.next,
    listBefore_of_sublist (ss a) (sub a) R.land,R.de,R.da,R.ea,R.dj,R.ej⟩

theorem certify (one : Unique src) (free : HalfBridgeFree (Before src) 6)
    (s : Rising src i j a x y z) (R : Back src x z a j v m d e) :
    footprint i j a d e x y z v m ∈ edges src := by
  have P : Peak src x y z a j := ⟨s.1.direct,s.1.last,s.2.2⟩
  exact mem_filter.mpr ⟨mem_univ _,i,j,a,d,e,x,y,z,v,m,s,
    ⟨P,fun _ _ _ Q => greatest one free P Q ⟨_,_,_,_,R⟩⟩,R,rfl⟩

end OnlineReachabilityPreservers.Crag
