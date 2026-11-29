import DirectedFlowCutGap.AddressedOriginalWires

/-! A feasible demand instance returns an integral cut. The general
completion theorem also allows a correct infeasibility result. -/
namespace DirectedFlowCutGap.AddressedOriginalFeasibility

open BinaryArithmetic
open scoped NNReal

theorem vertex_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ (r : PhysicalAmplifiedVertexSolver.Result n) (used : ℕ) (mask : RetainedGridState.Flags n),
      (AddressedOriginalWires.vertex κ mode source tape).1 = some ⟨n,r⟩ ∧ r.output = .cut mask ∧
      r.suffix = tape.drop used ∧ used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask) {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  obtain ⟨r,used,out,suffix,paid,valid⟩ := AddressedOriginalWires.vertex_complete κ mode D source tape parsed enough
  cases result : r.output with
  | invalid => simp only [result,EncodedVertexSolver.Valid] at valid
  | infeasible demand =>
    have noCut : ¬ ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
        {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by simpa only [result,EncodedVertexSolver.Valid] using valid
    exact (noCut feasible).elim
  | cut mask =>
    exact ⟨r,used,mask,out,result,suffix,paid,by simpa only [result,EncodedVertexSolver.Valid] using valid⟩

theorem edge_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : (Fin n × Fin n) → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {p | p ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ r used mask, (AddressedOriginalWires.edge κ mode source tape).1 = some ⟨n,r⟩ ∧ r.output = .cut mask ∧
      r.suffix = tape.drop used ∧ used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {p | p ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  obtain ⟨r,used,out,suffix,paid,valid⟩ := AddressedOriginalWires.edge_complete κ mode D source tape parsed enough
  cases result : r.output with
  | invalid => simp only [result,EncodedEdgeSolver.Valid] at valid
  | infeasible demand =>
    have noCut : ¬ ∃ w : (Fin n × Fin n) → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
        {p | p ∈ (EncodedEdgeInput.decodeInput D).demands} := by simpa only [result,EncodedEdgeSolver.Valid] using valid
    exact (noCut feasible).elim
  | cut mask =>
    have cut : EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
        IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
          {p | p ∈ (EncodedEdgeInput.decodeInput D).demands} := by simpa only [result,EncodedEdgeSolver.Valid] using valid
    exact ⟨r,used,mask,out,result,suffix,paid,cut.1,cut.2⟩

end DirectedFlowCutGap.AddressedOriginalFeasibility
