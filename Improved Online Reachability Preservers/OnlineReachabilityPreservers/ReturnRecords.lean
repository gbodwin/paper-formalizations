import OnlineReachabilityPreservers.InteriorCount

/-! Count every admissible continuation, with the starting vertex fixed.
Only the existence of a return is counted, so there is no multiplicity
from the choice of a path witnessing that return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p h : ℕ} {rows : Fin p → List V}

open scoped Classical in
noncomputable def records (rows : Fin p → List V) (h : ℕ) (x : V) :=
  (univ : Finset (Fin p × V × Fin p × V × Fin p)).filter fun t =>
    ∃ l, Entry rows h t.1 t.2.2.1 t.2.2.2.2 x t.2.1 t.2.2.2.1 l

theorem records_bound (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (x : V) : (records rows h x).card ≤ (h-1)*p := by
  classical
  let T := ↥(records rows h x)
  let i (t : T) := t.val.1
  let j (t : T) := t.val.2.2.1
  let c (t : T) := t.val.2.2.2.2
  let y (t : T) := t.val.2.1
  let z (t : T) := t.val.2.2.2.1
  have data (t : T) : ∃ l, Entry rows h (i t) (j t) (c t) x (y t) (z t) l :=
    (mem_filter.mp t.property).2
  choose l e using data
  have second (t u : T) (same : c t = c u) (eq : j t = j u) : t = u := by
    have q := e u
    rw [← same, ← eq] at q
    obtain ⟨left,mid,right⟩ := (e t).same_second q large free
    exact Subtype.ext (Prod.ext left (Prod.ext mid (Prod.ext eq (Prod.ext right same))))
  have cross (t u : T) (same : c t = c u) : i t ≠ j u := by
    have q := e u
    rw [← same] at q
    exact (e t).cross q (fun _ bound => free (bound.trans (by omega)))
  have hit (t u : T) (same : c t = c u) (le : i t ≤ i u) (ne : t ≠ u) :
      i t ∈ inner (l u) ∨ j t ∈ inner (l u) := by
    have q := e u
    rw [← same] at q
    exact (e t).hit q large free le (fun eq => ne (second t u same eq))
  simpa only [T,Fintype.card_fin,Fintype.card_coe, show h-2+1 = h-1 by omega] using
    Crown.keys c i j (fun t => inner (l t)) (fun t => bound (e t).len) hit second cross
      (fun t => (e t).below) (fun t => (e t).later)

end OnlineReachabilityPreservers.Detour.Interior
