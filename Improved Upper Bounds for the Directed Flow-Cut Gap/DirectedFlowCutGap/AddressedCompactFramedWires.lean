import DirectedFlowCutGap.AddressedCompactSourceInput
import DirectedFlowCutGap.AddressedCompactFullWires

/-! Both original graph wires use compact addressed literal framing, the
compact fractional table and the guarded compact hard cutoff. -/
namespace DirectedFlowCutGap.AddressedCompactFramedWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedCompactVertexRounding (run run_observe result_paid polynomial_bound)
open AddressedVertexRounding (Runner)
open AddressedCompactSourceInput (validationPolynomial validationPolynomial_eval)
open scoped NNReal

private def vertexEntry : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n) :=
  AddressedFractionalEntry.vertexWithReader AddressedCompactSourceInput.vertex AddressedCompactFractional.run

private theorem vertexEntry_value (source : Bits) :
    (vertexEntry source).1=(EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec :=
  AddressedFractionalEntry.vertexWithReader_value _ AddressedCompactSourceInput.vertex_value _ (fun D => (AddressedCompactFractional.run_value D).1) source

def vertexUsing (round : Runner) (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedPackedVertexWire.vertexUsing round vertexEntry κ mode source tape

theorem vertexUsing_value (round : Runner) (sound : Runner.Sound round)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertexUsing round κ mode source tape).1=(AddressedCompactFullWires.vertex κ mode source tape).1 := by
  rw [AddressedCompactFullWires.vertex_value,AddressedCompactOriginalWires.vertex_value,AddressedPackedVertexWire.vertex_value]
  exact AddressedPackedVertexWire.vertexUsing_value round sound vertexEntry vertexEntry_value κ mode source tape

theorem vertexUsing_polynomial (round : Runner) (accounted : Runner.Accounted round)
    (metered : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertexUsing round κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedVertexWire.vertexUsing_polynomial round accounted metered vertexEntry vertexEntry_value
    (AddressedFractionalEntry.vertexWithReader_polynomial _ AddressedCompactSourceInput.vertex_value validationPolynomial
      (fun source => (AddressedCompactSourceInput.vertex_paid source).trans_eq (validationPolynomial_eval source.length).symm)
      _ AddressedCompactFractional.run_polynomial)

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  vertexUsing run κ mode source tape

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1=(AddressedCompactFullWires.vertex κ mode source tape).1 :=
  vertexUsing_value run run_observe κ mode source tape

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertex κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  vertexUsing_polynomial run result_paid polynomial_bound

private def edgeEntry : Bits → Read (Σ n, AddressedFractionalEntry.EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader AddressedCompactSourceInput.edge AddressedCompactFractional.run

private theorem edgeEntry_value (source : Bits) :
    (edgeEntry source).1=(EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec :=
  AddressedFractionalEntry.edgeWithReader_value _ AddressedCompactSourceInput.edge_value _ (fun D => (AddressedCompactFractional.run_value D).1) source

def edgeUsing (round : Runner) (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedPackedEdgeWire.edgeUsing round edgeEntry κ mode source tape

theorem edgeUsing_value (round : Runner) (sound : Runner.Sound round)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeUsing round κ mode source tape).1=(AddressedCompactFullWires.edge κ mode source tape).1 := by
  rw [AddressedCompactFullWires.edge_value,AddressedCompactOriginalWires.edge_value,AddressedPackedEdgeWire.edge_value]
  exact AddressedPackedEdgeWire.edgeUsing_value round sound edgeEntry edgeEntry_value κ mode source tape

theorem edgeUsing_polynomial (round : Runner) (accounted : Runner.Accounted round)
    (metered : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (edgeUsing round κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedEdgeWire.edgeUsing_polynomial round accounted metered edgeEntry edgeEntry_value
    (AddressedFractionalEntry.edgeWithReader_polynomial _ AddressedCompactSourceInput.edge_value validationPolynomial
      (fun source => (AddressedCompactSourceInput.edge_paid source).trans_eq (validationPolynomial_eval source.length).symm)
      _ AddressedCompactFractional.run_polynomial)

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  edgeUsing run κ mode source tape

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1=(AddressedCompactFullWires.edge κ mode source tape).1 :=
  edgeUsing_value run run_observe κ mode source tape

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (edge κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  edgeUsing_polynomial run result_paid polynomial_bound

theorem vertex_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length) :
    ∃ out used, (vertex κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  simpa only [vertex_value] using AddressedCompactFullWires.vertex_complete κ mode D source tape parsed enough

theorem edge_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (edge κ mode source tape).1=some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  simpa only [edge_value] using AddressedCompactFullWires.edge_complete κ mode D source tape parsed enough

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
  simpa only [vertex_value] using AddressedCompactFullWires.vertex_cut κ mode D source tape parsed enough feasible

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
  simpa only [edge_value] using AddressedCompactFullWires.edge_cut κ mode D source tape parsed enough feasible

end DirectedFlowCutGap.AddressedCompactFramedWires
