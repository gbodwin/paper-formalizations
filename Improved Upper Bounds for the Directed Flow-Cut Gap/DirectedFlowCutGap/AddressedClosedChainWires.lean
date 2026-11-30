import DirectedFlowCutGap.AddressedClosedChainRounding
import DirectedFlowCutGap.AddressedCompactFramedWires

/-! Original compact framed wires with closed uniform-chain reads. -/
namespace DirectedFlowCutGap.AddressedClosedChainWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedClosedChainRounding (run run_observe result_paid polynomial_bound)
open scoped NNReal

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedCompactFramedWires.vertexUsing run κ mode source tape

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1=(AddressedCompactFramedWires.vertex κ mode source tape).1 :=
  (AddressedCompactFramedWires.vertexUsing_value run run_observe κ mode source tape).trans
    (AddressedCompactFramedWires.vertex_value κ mode source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertex κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedCompactFramedWires.vertexUsing_polynomial run result_paid polynomial_bound

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedCompactFramedWires.edgeUsing run κ mode source tape

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1=(AddressedCompactFramedWires.edge κ mode source tape).1 :=
  (AddressedCompactFramedWires.edgeUsing_value run run_observe κ mode source tape).trans
    (AddressedCompactFramedWires.edge_value κ mode source tape).symm

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (edge κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedCompactFramedWires.edgeUsing_polynomial run result_paid polynomial_bound

theorem vertex_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length) :
    ∃ out used, (vertex κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  simpa only [vertex_value] using AddressedCompactFramedWires.vertex_complete κ mode D source tape parsed enough

theorem edge_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (edge κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  simpa only [edge_value] using AddressedCompactFramedWires.edge_complete κ mode D source tape parsed enough

theorem vertex_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ (used : ℕ) (mask : RetainedGridState.Flags n),
      (vertex κ mode source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask)
        {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  simpa only [vertex_value] using AddressedCompactFramedWires.vertex_cut κ mode D source tape parsed enough feasible

theorem edge_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : (Fin n × Fin n) → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {p | p ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ used mask, (edge κ mode source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {p | p ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  simpa only [edge_value] using AddressedCompactFramedWires.edge_cut κ mode D source tape parsed enough feasible

end DirectedFlowCutGap.AddressedClosedChainWires
