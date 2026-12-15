import OnlineReachabilityPreservers.ZoneAmberArea

/-! Pay the packing cost before the sampling cut. All comparisons for the screening test stay in the original linear system. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
theorem prune {B : ℕ} (ss : ∀ i, (rows i).Nodup) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (few : Sparse rows B) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 12 * (∑ i, (kept i).length) + 6*B ∧
      IsEmpty (Corner kept) := by
  obtain ⟨E,small,hit⟩ := few.cover
  have inside := erasePieceIncidences_sublist rows E
  obtain ⟨kept,sub,share,sel⟩ := select_subrows rows (fun i => (inside i).nodup (ss i))
  have part (j) := (sub j).trans (inside j)
  refine ⟨kept,part,?_,⟨?_⟩⟩
  · rw [← erasePieceIncidences_mass_add_loss ss univ E]
    exact Nat.add_le_add share ((card_le_card inter_subset_right).trans small)
  intro t
  have absent {i x} (h : x ∈ kept i) : (i,x) ∉ E :=
    (mem_erasePieceIncidences.mp ((sub i).subset h)).2
  have h : Complete (lift ss part t) :=
    sel.complete one free ⟨t.xy.2.1,t.yz.2.1,t.zx.2.1⟩
  apply hit _ h
  rw [show Yew.marks (lift ss part t) = Yew.marks t from rfl]
  apply disjoint_left.mpr
  intro e he
  simp only [Yew.marks,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [absent t.xy.1,absent t.xy.2.1,absent t.yz.1,absent t.yz.2.1,
    absent t.zx.1,absent t.zx.2.1]

theorem safe {kept : Fin p → List (Fin n)} (none : IsEmpty (Corner kept)) :
    HalfSixIntervalTrianglesSafe kept := by
  have no (c : DirectedRowTriangle kept) := none.false (readAt c 0)
  exact ⟨fun _ t => (no (DirectedRowTriangle.ofTerminalPattern t)).elim,
    fun _ c => (no c).elim⟩

end OnlineReachabilityPreservers.Amber
