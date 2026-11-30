import DirectedFlowCutGap.ClosedShortcutMatrix
import DirectedFlowCutGap.RationalEdgeFactorRegions
import DirectedFlowCutGap.WeakCutExactMarginal

/-! Restrict factor search to loopless graphs and to nontrivial pairs with
a path. Both reductions preserve the threshold multicut problem. -/
namespace DirectedFlowCutGap.EdgeFactorSearchDomain

open scoped BigOperators NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open EncodedShortcutReachability (Input)
open RationalEdgeFactorRegions (Edge pairs mem_pairs)

section RemoveLoops

variable {V : Type} [Fintype V] [DecidableEq V]

private def nonloopEdges : Finset (V × V) :=
  Finset.univ.filter fun e => e.1 ≠ e.2

def withoutLoops (G : Digraph V) : Digraph V := restrictEdges G nonloopEdges

@[simp] theorem no_self_edge (G : Digraph V) (v : V) : ¬(withoutLoops G).Adj v v := by
  simp [withoutLoops, restrictEdges, nonloopEdges]

private theorem graphEdges_subset (G : Digraph V) : graphEdges (withoutLoops G) ⊆ graphEdges G := by
  intro e present
  exact (mem_graphEdges G e).mpr ((mem_graphEdges (withoutLoops G) e).mp present).1

theorem total_le (G : Digraph V) (w : V × V → ℝ≥0) :
    totalEdgeWeight (withoutLoops G) w ≤ totalEdgeWeight G w :=
  Finset.sum_le_sum_of_subset (graphEdges_subset G)

private def liftPath {G : Digraph V} {s t : V} (p : SimplePath G s t) :
    SimplePath (withoutLoops G) s t :=
  p.restrictTo nonloopEdges fun _ member => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.edge_ne member⟩

private def dropPath {G : Digraph V} {s t : V} (p : SimplePath (withoutLoops G) s t) : SimplePath G s t :=
  p.changeGraph fun i => (p.adjacent i).1

theorem threshold_eq (G : Digraph V) (w : V × V → ℝ≥0) :
    edgeThresholdDemands (withoutLoops G) w = edgeThresholdDemands G w := by
  ext e
  obtain ⟨s,t⟩ := e
  constructor
  · intro far
    apply (coe_le_edgeDistance_iff G w s t 1).mpr
    intro p
    exact (coe_le_edgeDistance_iff (withoutLoops G) w s t 1).mp far (liftPath p)
  · intro far
    apply (coe_le_edgeDistance_iff (withoutLoops G) w s t 1).mpr
    intro p
    exact (coe_le_edgeDistance_iff G w s t 1).mp far (dropPath p)

theorem transfer_factor (G : Digraph V) (w : V × V → ℝ≥0) {α : ℝ}
    (bound : HasEdgeRoundingFactor (withoutLoops G) w α) : HasEdgeRoundingFactor G w α := by
  refine ⟨bound.nonneg,fun c => ?_⟩
  obtain ⟨X,arcs,cut,price⟩ := bound.round c
  have original := arcs.trans (graphEdges_subset G)
  have same : edgeCutCost (withoutLoops G) c X = edgeCutCost G c X := by
    rw [edgeCutCost_eq_sum_of_subset (withoutLoops G) c arcs, edgeCutCost_eq_sum_of_subset G c original]
  have cheaper : weightedEdgeCost (withoutLoops G) c w ≤ weightedEdgeCost G c w :=
    Finset.sum_le_sum_of_subset (graphEdges_subset G)
  refine ⟨X,original,?_,?_⟩
  · intro s t far p
    rw [← threshold_eq G w] at far
    exact cut s t far (liftPath p)
  · rw [same] at price
    exact price.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr cheaper) bound.nonneg)

end RemoveLoops

private def fullClosure {n : ℕ} (A : Adjacency n) : Input n :=
  ⟨A,Vector.replicate n true⟩

/-- The closed matrix includes each distinct pair with a directed path. -/
def reachablePairs {n : ℕ} (A : Adjacency n) : List (Edge n) :=
  let closure := (ClosedShortcutMatrix.run (fullClosure A)).1
  (pairs n).filter fun e => closure[e.1.val][e.2.val]

theorem mem_reachablePairs {n : ℕ} (A : Adjacency n) (e : Edge n) :
    e ∈ reachablePairs A ↔ e.1 ≠ e.2 ∧ Nonempty (SimplePath (graph A) e.1 e.2) := by
  let D := fullClosure A
  have all : D.removedSet = Finset.univ := by
    ext v
    simp only [D, Input.mem_removedSet, fullClosure, Vector.getElem_replicate, Finset.mem_univ]
  have full : ShortcutReachability.restricted D.graph D.removedSet e.1 e.2 = D.graph := by
    ext u v
    simp [ShortcutReachability.restricted, all]
  unfold reachablePairs
  simp only [List.mem_filter, mem_pairs, true_and, ClosedShortcutMatrix.run_cell,
    Input.materialize_cell, Input.shortcut_true]
  change (e.1 ≠ e.2 ∧ Nonempty (SimplePath (ShortcutReachability.restricted D.graph D.removedSet e.1 e.2)
    e.1 e.2)) ↔ e.1 ≠ e.2 ∧ Nonempty (SimplePath D.graph e.1 e.2)
  rw [full]

end DirectedFlowCutGap.EdgeFactorSearchDomain
