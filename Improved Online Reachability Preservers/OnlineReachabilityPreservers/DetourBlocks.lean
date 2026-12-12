import OnlineReachabilityPreservers.DetourConvex

/-! Simultaneous width bounds after arbitrary rectangle restrictions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [LinearOrder V] [Fintype I]
  {rows : I → List V} {h k : ℕ}

theorem half_blocks (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (safe : ∀ n, 2 ≤ n → n ≤ max 2 (k-3) → IsEmpty (DirectedComparisonCycle rows n))
    (D L : ℕ) : HalfBridgeFree (Before (listRegularizedPaths rows D L)) k := by
  let copies := splitListVertices rows D
  have projected {i u v} (comparison : Before copies i u v) : Before rows i u.fst v.fst :=
    splitListVertices_step (ss i) comparison
  have copied := no_short_directed_comparison_cycles_of_projection (copies := copies)
    id (·.fst) (fun {_ _ _} => projected) safe
  have back : NoShortSplitReturn copies (·.fst) (k-3) :=
    noShortSplitReturn_of_no_short_directed_comparison_cycles (copies := copies)
      (·.fst) (fun {_ _ _} => projected) (fun n two small => safe n two (by omega))
  exact half_width copies L (fun i => splitListVertices_simple rows D i (ss i))
    (free.split_list_vertices_of_noShortSplitReturn (·.fst) (fun {_ _ _} => projected) back) copied

omit [Fintype I] in
theorem half_rectangles (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (pos : 0 < h) (range : k ≤ h+4) (safe : NoCycle rows h)
    (A : Finset V) (B : Finset I) (D L : ℕ) :
    HalfBridgeFree (Before (listRegularizedPaths (restrictListPaths rows A B) D L)) k := by
  refine half_blocks (rows := restrictListPaths rows A B) (k := k) (fun i => restrictListPath_nodup (ss i.val) A)
    (restrictListPaths_halfFree ss free A B) ?_ D L
  exact no_short_directed_comparison_cycles_of_projection (rows := rows)
    (copies := restrictListPaths rows A B) Subtype.val Subtype.val
    (fun {j _ _} => restrictListPaths_step (paths := rows) (A := A) (B := B) (i := j) (ss j.val)) (fun n two low => safe.directed n two (by omega))

end OnlineReachabilityPreservers.Detour
