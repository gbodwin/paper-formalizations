import DirectedFlowCutGap.AddressedSampleFramePairedWires

/-! Connect the reached clamped setup to the original paired solver
contracts for accepted literal inputs and sufficient tapes. -/
namespace DirectedFlowCutGap.ClampedPairedOriginalReference

open BinaryArithmetic AddressedSampleFramePairedWires

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertexWithClampedMachineSetup κ source tape).1 = (AddressedPairedVertex.run κ source tape).1 := by
  rw [(vertexWithClampedMachineSetup_refines κ source tape).1,
    ← (vertexWithCompactMachineCoverArithmetic_refines κ source tape).1,
    ← vertexWithCompactProjectionArithmetic_value κ source tape,
    ← (vertexWithProjectionSourceControls_refines κ source tape).1,
    ← vertexWithSharedProjectionControls_eq κ source tape,
    vertexWithSharedProjectionControls_value]

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edgeWithClampedMachineSetup κ source tape).1 = (AddressedPairedEdge.run κ source tape).1 := by
  rw [(edgeWithClampedMachineSetup_refines κ source tape).1,
    ← (edgeWithCompactMachineCoverArithmetic_refines κ source tape).1,
    ← edgeWithCompactProjectionArithmetic_value κ source tape,
    ← (edgeWithProjectionSourceControls_refines κ source tape).1,
    ← edgeWithSharedProjectionControls_eq κ source tape,
    edgeWithSharedProjectionControls_value]

theorem vertex_complete {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩)
    (enough : PhysicalPairedVertex.tapeBudget κ D ≤ tape.length) :
    ∃ out used, (vertexWithClampedMachineSetup κ source tape).1 = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedVertex.tapeBudget κ D ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  rw [vertex_value]
  exact AddressedPairedVertex.complete κ D source tape parsed enough

theorem edge_complete {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (edgeWithClampedMachineSetup κ source tape).1 = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  rw [edge_value]
  exact AddressedPairedEdge.complete κ D source tape parsed enough

end DirectedFlowCutGap.ClampedPairedOriginalReference
