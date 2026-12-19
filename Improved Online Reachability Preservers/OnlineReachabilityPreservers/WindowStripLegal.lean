import OnlineReachabilityPreservers.WindowStripNumbering

/-! The identity repair remains admissible after relabeling. -/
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

theorem free (ok : HalfBridgeFree (Before rows) 6) :
    HalfBridgeFree (Before e.paths) 6 := by
  intro k h a early
  let u : Bridge (Before (fun i => rows (e.label i))) k :=
    a.mapVertices e.vertex e.vertex.injective fun _ _ _ t => (e.step nd).mpr t
  exact ok h (u.mapPaths e.label e.label.injective (fun _ _ _ t => t)) (e.label.strictMono early)

omit nd [DecidableEq V] in
theorem linear
    (lin : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) :
    ∀ ⦃i j x y⦄, i ≠ j → x ∈ e.paths i → x ∈ e.paths j → y ∈ e.paths i → y ∈ e.paths j → x = y :=
  fun _ _ _ _ ne a b c d => e.vertex.injective
    (lin (e.label.injective.ne ne) (e.on.mpr a) (e.on.mpr b) (e.on.mpr c) (e.on.mpr d))

theorem safe (ok : ∀ P z B, ¬ SharedDeparture rows P z B) :
    ∀ P z B, ¬ SharedDeparture e.paths P z B := by
  rintro P z B ⟨C,R,x,y,u,t,hb,hc,hr,xy,yz,zu,ux,yt,zt,lt⟩
  exact ok (e.label P) (e.vertex z) (e.label B)
    ⟨_,_,_,_,_,_,e.label.injective.ne hb,e.label.injective.ne hc,e.label.injective.ne hr,
      (e.step nd).mpr xy,(e.step nd).mpr yz,(e.step nd).mpr zu,(e.step nd).mpr ux,
      (e.step nd).mpr yt,(e.step nd).mpr zt,e.label.strictMono lt⟩

end Numbering
end OnlineReachabilityPreservers.WindowStrip
