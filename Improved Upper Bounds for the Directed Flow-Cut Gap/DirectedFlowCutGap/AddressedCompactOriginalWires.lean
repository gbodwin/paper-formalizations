import DirectedFlowCutGap.AddressedCompactFractional
import DirectedFlowCutGap.AddressedPackedFeasibility

/-! Use the compact fractional table through both original graph sources.
The checked charged source parser preserves the original literal wire format.
Rounding, amplification, and cut projection are shared with the earlier addressed entries. -/
namespace DirectedFlowCutGap.AddressedCompactOriginalWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open scoped NNReal

private def vertexEntry : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n) :=
  AddressedFractionalEntry.vertexWithReader ChargedSourceAssembly.vertex AddressedCompactFractional.run

private def edgeEntry : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader ChargedSourceAssembly.edge AddressedCompactFractional.run

private theorem vertexEntry_value (source : Bits) :
    (vertexEntry source).1=(EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec :=
  AddressedFractionalEntry.vertexWithReader_value _ ChargedSourceAssembly.vertex_value _ (fun D => (AddressedCompactFractional.run_value D).1) source

private theorem edgeEntry_value (source : Bits) :
    (edgeEntry source).1=(EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec :=
  AddressedFractionalEntry.edgeWithReader_value _ ChargedSourceAssembly.edge_value _ (fun D => (AddressedCompactFractional.run_value D).1) source

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedPackedVertexWire.vertexWith vertexEntry κ mode source tape

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedPackedEdgeWire.edgeWith edgeEntry κ mode source tape

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1=(AddressedPackedVertexWire.vertex κ mode source tape).1 :=
  (AddressedPackedVertexWire.vertexWith_value vertexEntry vertexEntry_value κ mode source tape).trans
    (AddressedPackedVertexWire.vertex_value κ mode source tape).symm

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1=(AddressedPackedEdgeWire.edge κ mode source tape).1 :=
  (AddressedPackedEdgeWire.edgeWith_value edgeEntry edgeEntry_value κ mode source tape).trans
    (AddressedPackedEdgeWire.edge_value κ mode source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertex κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedVertexWire.vertexWith_polynomial vertexEntry vertexEntry_value
    (AddressedFractionalEntry.vertexWithReader_polynomial _ ChargedSourceAssembly.vertex_value
      ChargedSourceAssembly.parsePolynomial
      (fun source => (ChargedSourceAssembly.vertex_paid source).trans_eq
        (ChargedSourceAssembly.parsePolynomial_eval source.length).symm)
      _ AddressedCompactFractional.run_polynomial)

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (edge κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedEdgeWire.edgeWith_polynomial edgeEntry edgeEntry_value
    (AddressedFractionalEntry.edgeWithReader_polynomial _ ChargedSourceAssembly.edge_value
      ChargedSourceAssembly.parsePolynomial
      (fun source => (ChargedSourceAssembly.edge_paid source).trans_eq
        (ChargedSourceAssembly.parsePolynomial_eval source.length).symm)
      _ AddressedCompactFractional.run_polynomial)

theorem vertex_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length) :
    ∃ out used, (vertex κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  simpa only [vertex_value] using AddressedPackedVertexWire.vertex_complete κ mode D source tape parsed enough

theorem edge_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (edge κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  simpa only [edge_value] using AddressedPackedEdgeWire.edge_complete κ mode D source tape parsed enough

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
  simpa only [vertex_value] using AddressedPackedFeasibility.vertex_cut κ mode D source tape parsed enough feasible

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
  simpa only [edge_value] using AddressedPackedFeasibility.edge_cut κ mode D source tape parsed enough feasible

end DirectedFlowCutGap.AddressedCompactOriginalWires
