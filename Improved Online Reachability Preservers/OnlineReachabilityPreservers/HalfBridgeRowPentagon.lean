import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import OnlineReachabilityPreservers.HalfBridgeReversalGraphs

/-! A nonbipartite graph of row reversals with all-size full-bridge exclusion. -/

namespace OnlineReachabilityPreservers

/-- Each of the five neighboring row pairs shares two vertices in reverse order. -/
noncomputable def rowReversalPentagonPaths : Fin 5 → List (RowReversalVertex (SimpleGraph.cycleGraph 5) 2) :=
  rowReversalPaths (SimpleGraph.cycleGraph 5) 2

theorem rowReversalPentagonPaths_halfFree (cutoff : ℕ) :
    HalfBridgeFree (SourceAudit.BeforeIn rowReversalPentagonPaths) cutoff :=
  rowReversalPaths_halfFree (SimpleGraph.cycleGraph 5) 2 cutoff

private theorem rowPentagon_no_triangle : ∀ a b c : Fin 5,
    (SimpleGraph.cycleGraph 5).Adj a b → (SimpleGraph.cycleGraph 5).Adj b c →
    ¬ (SimpleGraph.cycleGraph 5).Adj c a := by decide

private theorem rowPentagon_no_square : ∀ a b c d : Fin 5,
    a≠c → b≠d → (SimpleGraph.cycleGraph 5).Adj a b → (SimpleGraph.cycleGraph 5).Adj b c →
    (SimpleGraph.cycleGraph 5).Adj c d → ¬ (SimpleGraph.cycleGraph 5).Adj d a := by decide

theorem rowReversalPentagonPaths_fullFree :
    BridgeFree (SourceAudit.BeforeIn rowReversalPentagonPaths) 4 := by
  apply rowReversalPaths_bridgeFree_of_row_cycles
  intro k fits
  rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
  · intro rows _ chain
    exact rowPentagon_no_triangle (rows 0) (rows 1) (rows 2) (chain 0) (chain 1)
  · intro rows distinct chain
    have across₁ : rows 0≠rows 2 := fun same => (by decide : (0 : Fin 4)≠2) (distinct same)
    have across₂ : rows 1≠rows 3 := fun same => (by decide : (1 : Fin 4)≠3) (distinct same)
    exact rowPentagon_no_square (rows 0) (rows 1) (rows 2) (rows 3) across₁ across₂ (chain 0) (chain 1) (chain 2)

/-- Every assignment of two classes leaves a reversed comparison inside a class. -/
theorem rowReversalPentagonPaths_same_class (classes : Fin 5 → Bool) :
    ∃ a b : Fin 5, a≠b ∧ classes a=classes b ∧
      ∃ x y, SourceAudit.BeforeIn rowReversalPentagonPaths a x y ∧
        SourceAudit.BeforeIn rowReversalPentagonPaths b y x := by
  have monochromatic : ∀ labels : Fin 5 → Bool,
      ∃ a b : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b ∧ labels a=labels b := by decide
  obtain ⟨a,b,edge,color⟩ := monochromatic classes
  exact ⟨a,b,edge.ne,color,(rowReversalPaths_reverse_iff (SimpleGraph.cycleGraph 5) (by decide : 2≤2) a b).mpr edge⟩

/-- The five rows are simple, nonempty and distinct as lists. -/
theorem rowReversalPentagonPaths_valid :
    Function.Injective rowReversalPentagonPaths ∧
      ∀ row, rowReversalPentagonPaths row≠[] ∧ (rowReversalPentagonPaths row).Nodup := by
  have neighbor : ∀ row : Fin 5, (SimpleGraph.cycleGraph 5).Adj row (row+1) := by decide
  have nonempty (row : Fin 5) : rowReversalPentagonPaths row≠[] :=
    rowReversalPaths_ne_nil (by decide : 2≤2) (neighbor row)
  exact ⟨fun {a b} equal =>
    rowReversalPaths_injOn_nonempty (SimpleGraph.cycleGraph 5) (by decide : 2≤2) (nonempty a) (nonempty b) equal,
      fun row => ⟨nonempty row,rowReversalPaths_simple (SimpleGraph.cycleGraph 5) 2 row⟩⟩

private def rowPentagonPair (a b : Fin 5) : Fin 5 ×ₗ Fin 5 :=
  toLex (min a b,max a b)

private theorem rowPentagon_no_ordered_five : ∀ a b c d e : Fin 5,
    (SimpleGraph.cycleGraph 5).Adj a b → (SimpleGraph.cycleGraph 5).Adj b c →
    (SimpleGraph.cycleGraph 5).Adj c d → (SimpleGraph.cycleGraph 5).Adj d e →
    (SimpleGraph.cycleGraph 5).Adj e a →
    ¬ (rowPentagonPair a b≤rowPentagonPair b c ∧ rowPentagonPair b c≤rowPentagonPair c d ∧
      rowPentagonPair c d≤rowPentagonPair d e ∧ rowPentagonPair d e≤rowPentagonPair e a) := by decide

/-- The five distinct rows actually exclude full bridges at every cutoff. -/
theorem rowReversalPentagonPaths_fullFree_all (cutoff : ℕ) :
    BridgeFree (SourceAudit.BeforeIn rowReversalPentagonPaths) cutoff := by
  intro k _
  refine ⟨fun bridge => ?_⟩
  by_cases small : k+2≤4
  · exact (rowReversalPentagonPaths_fullFree small).false bridge
  cases k with
  | zero => exact small (by decide)
  | succ k =>
    obtain ⟨rows,distinct,chain,close,order⟩ := rowReversalPaths_bridge_gives_ordered_cycle bridge
    have count : k+3≤5 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rows distinct
    have size : k=2 := by omega
    subst k
    exact rowPentagon_no_ordered_five (rows 0) (rows 1) (rows 2) (rows 3) (rows 4)
      (chain 0) (chain 1) (chain 2) (chain 3) close
      ⟨order (by decide : (0 : Fin 5)≤1), order (by decide : (1 : Fin 5)≤2),
        order (by decide : (2 : Fin 5)≤3), order (by decide : (3 : Fin 5)≤4)⟩

end OnlineReachabilityPreservers
