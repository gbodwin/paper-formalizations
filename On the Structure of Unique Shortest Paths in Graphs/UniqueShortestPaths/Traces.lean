import UniqueShortestPaths.Marking

/-! Read individual boundary arcs of characteristic disks. Halves run
from each corner to a marked point in the arc. Equal vertex labels,
loops, parallel edges and folds within a traversal are allowed. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Topology Set Pairing
open scoped Classical unitInterval
variable {J V E X : Type*} [TopologicalSpace X]

structure Skeleton (V E X : Type*) [TopologicalSpace X] where
  vertex : V → X
  injective : Function.Injective vertex
  edge : E → C(Segment,X)
  pole : E → Bool → V
  bound : ∀ e t, edge e (signed t 0) = vertex (pole e t)
  interval : ∀ e, IsEmbedding (fun z : innerSeg => edge e z.val)
  distinct : ∀ e d r s, r ∈ innerSeg → s ∈ innerSeg → edge e r = edge d s → e = d
  away : ∀ e r, r ∈ innerSeg → ∀ v, edge e r ≠ vertex v

def endAt (P : J → Path V) (d : Dart P) (t : Bool) :=
  if t then (ends P d).2 else (ends P d).1

def visit (P : J → Path V) (d : Dart P) := (foot P d).1

structure Traces (s : Skeleton V E X) (P : J → Path V) (F : J → C(Disk,X)) where
  name : Dart P → E
  arm : Dart P → Bool → C(I,Disk)
  circle : ∀ d t r, ‖(arm d t r).val‖ = 1
  join : ∀ d, arm d false 1 = arm d true 1
  cover : ∀ i z, ‖(z : Disk).val‖ = 1 →
    ∃ d t r, visit P d = i ∧ arm d t r = z
  separate : ∀ d t r d' t' r', 0 < r → 0 < r' →
    visit P d = visit P d' → arm d t r = arm d' t' r' → d = d'
  corner : ∀ d t, F (visit P d) (arm d t 0) = s.vertex (endAt P d t)
  interior : ∀ d t r, 0 < r →
    F (visit P d) (arm d t r) ∈ s.edge (name d) '' innerSeg
  whole : ∀ d, range (s.edge (name d)) =
    ⋃ t, range (fun r => F (visit P d) (arm d t r))

namespace Traces
variable {s : Skeleton V E X} {P : J → Path V} {F : J → C(Disk,X)} (a : Traces s P F)

theorem unordered (d : Dart P) : Unordered (ends P d)
    (s.pole (a.name d) false,s.pole (a.name d) true) := by
  have fromPole (t : Bool) : ∃ k, s.pole (a.name d) t = endAt P d k := by
    have hx : s.vertex (s.pole (a.name d) t) ∈ range (s.edge (a.name d)) :=
      ⟨_,s.bound _ _⟩
    rw [a.whole] at hx
    obtain ⟨k,r,he⟩ := mem_iUnion.mp hx
    rcases (show 0 ≤ r from unitInterval.nonneg r).eq_or_lt with hr|hr
    · subst r
      exact ⟨k,s.injective (he.symm.trans (a.corner d k))⟩
    obtain ⟨u,hu,eu⟩ := a.interior d k r hr
    exact (s.away _ _ hu _ (eu.trans he)).elim
  have toPole (t : Bool) : ∃ k, endAt P d t = s.pole (a.name d) k := by
    have hx : s.vertex (endAt P d t) ∈ range (s.edge (a.name d)) := by
      rw [a.whole]
      exact mem_iUnion.mpr ⟨t,0,a.corner d t⟩
    obtain ⟨z,he⟩ := hx
    obtain ⟨k,r,rfl⟩ := signed_full z
    rcases r.property.1.eq_or_lt with hr|hr
    · obtain rfl : r = 0 := Subtype.ext hr.symm
      exact ⟨k,s.injective (he.symm.trans (s.bound _ _))⟩
    exact (s.away _ _ ((inner_signed _ _).mpr hr) _ he).elim
  obtain ⟨i,hi⟩ := fromPole false
  obtain ⟨j,hj⟩ := fromPole true
  obtain ⟨k,hk⟩ := toPole false
  obtain ⟨l,hl⟩ := toPole true
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [endAt,Bool.false_eq_true,↓reduceIte] at hi hj hk hl <;>
    simp only [Unordered,Prod.swap_prod_mk,Prod.ext_iff] <;> grind

/-- A local order test on open subarcs, with no endpoint equalities
between different faces. The arrows orient the geometric edge intervals. -/
def Follows (arrow : E → Bool) : Prop :=
  ∀ d t r, 0 < r → r < 1 →
    ∃ u, F (visit P d) (a.arm d t r) = s.edge (a.name d) (signed (xor (arrow (a.name d)) t) u)

theorem ordered [T2Space X] {arrow : E → Bool} (h : a.Follows arrow) (d : Dart P) :
    ends P d = (s.pole (a.name d) (arrow (a.name d)),s.pole (a.name d) (!arrow (a.name d))) := by
  have eq (t : Bool) : endAt P d t = s.pole (a.name d) (xor (arrow (a.name d)) t) := by
    let k := xor (arrow (a.name d)) t
    let f := fun r => F (visit P d) (a.arm d t r)
    let g := fun r => s.edge (a.name d) (signed k r)
    have hf : Continuous f := (F _).continuous.comp (a.arm _ _).continuous
    have hg : Continuous g := (s.edge _).continuous.comp
      (splitSeg.continuous.comp (continuous_const.prodMk continuous_id))
    have hz : (0 : I) ∈ closure (Ioo (0 : I) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl,zero_le_one⟩
    have h0 : f 0 ∈ range g := by
      have sub : Ioo (0 : I) 1 ⊆ f ⁻¹' range g := by
        intro r hr
        obtain ⟨u,hu⟩ := h d t r hr.1 hr.2
        exact ⟨u,hu.symm⟩
      exact closure_minimal sub ((isCompact_range hg).isClosed.preimage hf) hz
    obtain ⟨r,hr⟩ := h0
    have he : s.edge (a.name d) (signed k r) = s.vertex (endAt P d t) :=
      hr.trans (a.corner d t)
    rcases r.property.1.eq_or_lt with hr|hr
    · obtain rfl : r = 0 := Subtype.ext hr.symm
      exact s.injective (he.symm.trans (s.bound _ _))
    exact (s.away _ _ ((inner_signed _ _).mpr hr) _ he).elim
  exact Prod.ext (by simpa [endAt] using eq false) (by simpa [endAt] using eq true)

end Traces
end UniqueShortestPaths.Surface
