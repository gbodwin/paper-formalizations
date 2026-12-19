import OnlineReachabilityPreservers.WindowStripNumbering

/-! All arc and early-return witnesses lift in both directions, including
their third vertex. Hence the maxima used by the two scores agree. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type} [LinearOrder I] [DecidableEq V] {b n : ℕ} {rows : I → List V}

namespace Numbering
variable (e : Numbering rows b n) (nd : ∀ i, (rows i).Nodup)
include nd

theorem arc {i : Fin b} {x y : Fin n} :
    RowArcStart rows (e.label i) (e.vertex x) (e.vertex y) ↔ RowArcStart e.paths i x y := by
  rw [RowArcStart,RowArcStart,e.step nd]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,s,t,hr,hs,h⟩
    obtain ⟨R,rfl⟩ := e.label.surjective r
    obtain ⟨S,rfl⟩ := e.label.surjective s
    have on : t ∈ rows (e.label R) := h.elim (fun a => a.1.2.1) (fun a => a.1.1)
    obtain ⟨z,_,rfl⟩ := e.lift on
    refine ⟨R,S,z,fun a => hr (congrArg _ a),fun a => hs (congrArg _ a),?_⟩
    simpa only [e.step nd,OrderIso.lt_iff_lt] using h
  rintro ⟨R,S,z,hr,hs,h⟩
  refine ⟨e.label R,e.label S,e.vertex z,e.label.injective.ne hr,e.label.injective.ne hs,?_⟩
  simpa only [e.step nd,OrderIso.lt_iff_lt] using h

theorem early {i : Fin b} {x y : Fin n} :
    RowEarlyStart rows (e.label i) (e.vertex x) (e.vertex y) ↔ RowEarlyStart e.paths i x y := by
  rw [RowEarlyStart,RowEarlyStart,e.step nd]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,s,t,hr,hs,a,b,h⟩
    obtain ⟨R,rfl⟩ := e.label.surjective r
    obtain ⟨S,rfl⟩ := e.label.surjective s
    obtain ⟨z,_,rfl⟩ := e.lift a.2.1
    exact ⟨R,S,z,fun q => hr (congrArg _ q),fun q => hs (congrArg _ q),
      (e.step nd).mp a,(e.step nd).mp b,e.label.lt_iff_lt.mp h⟩
  rintro ⟨R,S,z,hr,hs,a,b,h⟩
  exact ⟨e.label R,e.label S,e.vertex z,e.label.injective.ne hr,e.label.injective.ne hs,
    (e.step nd).mpr a,(e.step nd).mpr b,e.label.strictMono h⟩

theorem score {i : Fin b} {A : V → Prop} {a : Fin n → Prop}
    (same : ∀ x, A (e.vertex x) ↔ a x) :
    rowStartRank e.paths i a = rowStartRank rows (e.label i) A := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    have on := List.mem_toFinset.mp m
    rw [← e.rank nd on]
    exact le_rowStartRank _ (e.on.mpr on) ((same x).mpr h)
  apply Finset.sup_le
  intro y hy
  obtain ⟨m,h⟩ := mem_filter.mp hy
  obtain ⟨x,on,rfl⟩ := e.lift (List.mem_toFinset.mp m)
  rw [e.rank nd on]
  exact le_rowStartRank _ on ((same x).mp h)

end Numbering
end OnlineReachabilityPreservers.WindowStrip
