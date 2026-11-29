import DirectedFlowCutGap.AddressedPackedVertexWire
import DirectedFlowCutGap.AddressedPackedEdgeWire
import DirectedFlowCutGap.AddressedOriginalFeasibility

/-! A valid source with enough tape and a feasible comparator gives a cut
through the addressed rounding solver entries. -/
namespace DirectedFlowCutGap.AddressedPackedFeasibility

open BinaryArithmetic
open scoped NNReal

theorem vertex_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ (used : ℕ) (mask : RetainedGridState.Flags n),
      (AddressedPackedVertexWire.vertex κ mode source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask)
        {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  obtain ⟨r,used,mask,output,cut,suffix,within,valid⟩ :=
    AddressedOriginalFeasibility.vertex_cut κ mode D source tape parsed enough feasible
  refine ⟨used,mask,?_,within,valid⟩
  rw [AddressedPackedVertexWire.vertex_value,output]
  simp only [Option.map_some,AddressedFractionalWires.observeVertex,PhysicalAmplifiedVertexSolver.Result.observe,cut,suffix]

theorem edge_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : (Fin n × Fin n) → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {p | p ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ used mask, (AddressedPackedEdgeWire.edge κ mode source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {p | p ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  obtain ⟨r,used,mask,output,cut,suffix,within,sub,valid⟩ :=
    AddressedOriginalFeasibility.edge_cut κ mode D source tape parsed enough feasible
  refine ⟨used,mask,?_,within,sub,valid⟩
  rw [AddressedPackedEdgeWire.edge_value,output]
  simp only [Option.map_some,AddressedFractionalWires.observeEdge,PhysicalAmplifiedEdgeSolver.EdgeResult.observe,cut,suffix]

end DirectedFlowCutGap.AddressedPackedFeasibility
