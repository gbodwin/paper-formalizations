import DirectedFlowCutGap.AddressedSharedPairedWires
import DirectedFlowCutGap.AddressedBinaryPlanWires

/-! The original paired solver shares a single measured binary fractional
plan. Replacing the upstream preparation changes its charge while leaving
the paired continuation and complete optional result unchanged. -/
namespace DirectedFlowCutGap.AddressedBinaryPairedWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open PhysicalIntegerRoundingCost (eval_mono)
open scoped NNReal

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsing AddressedBinaryPlanWires.vertexEntry κ source tape

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsing AddressedBinaryPlanWires.edgeEntry κ source tape

theorem vertex_replace (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedSharedPairedWires.vertex κ source tape).1 ∧
      (vertex κ source tape).2+(AddressedCompactFramedWires.vertexEntry source).2=
        (AddressedSharedPairedWires.vertex κ source tape).2+(AddressedBinaryPlanWires.vertexEntry source).2 :=
  AddressedSharedPairedWires.vertexUsing_replace _ κ source tape
    ((AddressedBinaryPlanWires.vertexEntry_value source).trans (AddressedCompactFramedWires.vertexEntry_value source).symm)

theorem edge_replace (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedSharedPairedWires.edge κ source tape).1 ∧
      (edge κ source tape).2+(AddressedCompactFramedWires.edgeEntry source).2=
        (AddressedSharedPairedWires.edge κ source tape).2+(AddressedBinaryPlanWires.edgeEntry source).2 :=
  AddressedSharedPairedWires.edgeUsing_replace _ κ source tape
    ((AddressedBinaryPlanWires.edgeEntry_value source).trans (AddressedCompactFramedWires.edgeEntry_value source).symm)

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedPairedVertex.run κ source tape).1 :=
  (vertex_replace κ source tape).1.trans (AddressedSharedPairedWires.vertex_refines κ source tape).1

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedPairedEdge.run κ source tape).1 :=
  (edge_replace κ source tape).1.trans (AddressedSharedPairedWires.edge_refines κ source tape).1

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2≤p.eval (source.length+κ) := by
  obtain ⟨paired,hPaired⟩ := AddressedSharedPairedWires.vertex_polynomial
  obtain ⟨entry,hEntry⟩ := AddressedBinaryPlanWires.vertexEntry_polynomial
  refine ⟨paired+entry,fun κ source tape => ?_⟩
  calc
    _ ≤ (vertex κ source tape).2+(AddressedCompactFramedWires.vertexEntry source).2 := Nat.le_add_right _ _
    _ = _ := (vertex_replace κ source tape).2
    _ ≤ _ := by
      rw [eval_add]
      exact Nat.add_le_add (hPaired κ source tape) ((hEntry source).trans
        (eval_mono entry (Nat.le_add_right source.length κ)))

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2≤p.eval (source.length+κ) := by
  obtain ⟨paired,hPaired⟩ := AddressedSharedPairedWires.edge_polynomial
  obtain ⟨entry,hEntry⟩ := AddressedBinaryPlanWires.edgeEntry_polynomial
  refine ⟨paired+entry,fun κ source tape => ?_⟩
  calc
    _ ≤ (edge κ source tape).2+(AddressedCompactFramedWires.edgeEntry source).2 := Nat.le_add_right _ _
    _ = _ := (edge_replace κ source tape).2
    _ ≤ _ := by
      rw [eval_add]
      exact Nat.add_le_add (hPaired κ source tape) ((hEntry source).trans
        (eval_mono entry (Nat.le_add_right source.length κ)))

theorem vertex_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertex κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  have output : (fun tape => ((vertex κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
      AddressedPairedVertex.tapeOutput n κ source := by
    funext tape
    rw [vertex_value]
    rfl
  rw [output]
  exact AddressedPairedVertex.fairTape κ D source parsed

theorem edge_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edge κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  have output : (fun tape => ((edge κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
      AddressedPairedEdge.tapeOutput n κ source := by
    funext tape
    rw [edge_value]
    rfl
  rw [output]
  exact AddressedPairedEdge.fairTape κ D source parsed

theorem vertex_cut {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) (enough : PhysicalPairedVertex.tapeBudget κ D≤tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ used mask, (vertex κ source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedVertex.tapeBudget κ D ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask)
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  simpa only [vertex_value] using AddressedPairedVertex.cut κ D source tape parsed enough feasible

theorem edge_cut {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D)≤tape.length)
    (feasible : ∃ w : EncodedEdgeGadget.Pair n → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ used mask, (edge κ source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  simpa only [edge_value] using AddressedPairedEdge.cut κ D source tape parsed enough feasible

end DirectedFlowCutGap.AddressedBinaryPairedWires
