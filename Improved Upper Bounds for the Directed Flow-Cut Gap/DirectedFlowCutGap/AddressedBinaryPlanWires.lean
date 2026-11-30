import DirectedFlowCutGap.AddressedClosedChainWires
import DirectedFlowCutGap.AddressedBinaryPlan

/-! The measured binary input and fractional recurrence, followed by the
existing controlled compact rounding and projection. -/
namespace DirectedFlowCutGap.AddressedBinaryPlanWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedClosedChainRounding (run run_observe result_paid polynomial_bound)
open ChargedSourceAssembly (parsePolynomial parsePolynomial_eval)
open scoped NNReal

def vertexEntry : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n) :=
  AddressedFractionalEntry.vertexWithReader ChargedSourceAssembly.vertex AddressedBinaryPlan.run

theorem vertexEntry_value (source : Bits) :
    (vertexEntry source).1=(EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec :=
  AddressedFractionalEntry.vertexWithReader_value _ ChargedSourceAssembly.vertex_value _ AddressedBinaryPlan.run_value source

def edgeEntry : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader ChargedSourceAssembly.edge AddressedBinaryPlan.run

theorem edgeEntry_value (source : Bits) :
    (edgeEntry source).1=(EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec :=
  AddressedFractionalEntry.edgeWithReader_value _ ChargedSourceAssembly.edge_value _ AddressedBinaryPlan.run_value source

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedPackedVertexWire.vertexUsing run vertexEntry κ mode source tape

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1=(AddressedClosedChainWires.vertex κ mode source tape).1 := by
  rw [AddressedClosedChainWires.vertex_value,AddressedCompactFramedWires.vertex_value,
    AddressedCompactFullWires.vertex_value,AddressedCompactOriginalWires.vertex_value,AddressedPackedVertexWire.vertex_value]
  exact AddressedPackedVertexWire.vertexUsing_value run run_observe vertexEntry vertexEntry_value κ mode source tape

theorem vertexEntry_polynomial : ∃ p : Polynomial ℕ, ∀ source, (vertexEntry source).2≤p.eval source.length :=
  AddressedFractionalEntry.vertexWithReader_polynomial _ ChargedSourceAssembly.vertex_value parsePolynomial
    (fun source => (ChargedSourceAssembly.vertex_paid source).trans_eq (parsePolynomial_eval source.length).symm)
    _ AddressedBinaryPlan.run_polynomial

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertex κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedVertexWire.vertexUsing_polynomial run result_paid polynomial_bound vertexEntry vertexEntry_value
    vertexEntry_polynomial

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedPackedEdgeWire.edgeUsing run edgeEntry κ mode source tape

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1=(AddressedClosedChainWires.edge κ mode source tape).1 := by
  rw [AddressedClosedChainWires.edge_value,AddressedCompactFramedWires.edge_value,
    AddressedCompactFullWires.edge_value,AddressedCompactOriginalWires.edge_value,AddressedPackedEdgeWire.edge_value]
  exact AddressedPackedEdgeWire.edgeUsing_value run run_observe edgeEntry edgeEntry_value κ mode source tape

theorem edgeEntry_polynomial : ∃ p : Polynomial ℕ, ∀ source, (edgeEntry source).2≤p.eval source.length :=
  AddressedFractionalEntry.edgeWithReader_polynomial _ ChargedSourceAssembly.edge_value parsePolynomial
    (fun source => (ChargedSourceAssembly.edge_paid source).trans_eq (parsePolynomial_eval source.length).symm)
    _ AddressedBinaryPlan.run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (edge κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedEdgeWire.edgeUsing_polynomial run result_paid polynomial_bound edgeEntry edgeEntry_value
    edgeEntry_polynomial

theorem vertex_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length) :
    ∃ out used, (vertex κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  simpa only [vertex_value] using AddressedClosedChainWires.vertex_complete κ mode D source tape parsed enough

theorem edge_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (edge κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  simpa only [edge_value] using AddressedClosedChainWires.edge_complete κ mode D source tape parsed enough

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
  simpa only [vertex_value] using AddressedClosedChainWires.vertex_cut κ mode D source tape parsed enough feasible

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
  simpa only [edge_value] using AddressedClosedChainWires.edge_cut κ mode D source tape parsed enough feasible

end DirectedFlowCutGap.AddressedBinaryPlanWires
