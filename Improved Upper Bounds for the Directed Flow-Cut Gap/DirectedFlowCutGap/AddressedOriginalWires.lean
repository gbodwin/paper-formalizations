import DirectedFlowCutGap.AddressedCachedSourceInput
import DirectedFlowCutGap.PaidFramedVertexWire
import DirectedFlowCutGap.PaidDirectEdgeWire

/-! The original solvers accept the addressed source stage. The observable
result and unread tape agree pointwise with the earlier framed entries. -/
namespace DirectedFlowCutGap.AddressedOriginalWires

open BinaryArithmetic
open PhysicalCoverAccess (Read)
open PhysicalAmplifiedVertexSolver (Result)
open PhysicalAmplifiedEdgeSolver (EdgeResult)

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read (Σ n, Result n) := do
  let ⟨n,D⟩ ← AddressedCachedSourceInput.vertex source
  let got := PaidFramedVertexWire.run κ mode D tape
  (got.1.map (fun cut => ⟨n,cut⟩),got.2+8)

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read (Σ n, EdgeResult n) := do
  let ⟨n,D⟩ ← AddressedCachedSourceInput.edge source
  let got := PaidDirectEdgeWire.runOn κ mode D tape
  (got.1.map (fun cut => ⟨n,cut⟩),got.2+8)

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1 = (PaidFramedVertexWire.vertexWithCost κ mode source tape).1 := by
  simp only [vertex,PaidFramedVertexWire.vertexWithCost,Read.bind_value,AddressedCachedSourceInput.vertex_value,
    PhysicalSourceInputJoin.vertex_value]

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1 = (PaidDirectEdgeWire.edgeWithCost κ mode source tape).1 := by
  simp only [edge,PaidDirectEdgeWire.edgeWithCost,Read.bind_value,AddressedCachedSourceInput.edge_value,
    PhysicalSourceInputJoin.edge_value]

theorem vertex_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length) :
    ∃ r used, (vertex κ mode source tape).1 = some ⟨n,r⟩ ∧ r.suffix = tape.drop used ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) r.output := by
  rw [vertex_value]
  exact PaidFramedVertexWire.complete κ mode D source tape parsed enough

theorem edge_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ r used, (edge κ mode source tape).1 = some ⟨n,r⟩ ∧ r.suffix = tape.drop used ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) r.output := by
  rw [edge_value]
  exact PaidDirectEdgeWire.complete κ mode D source tape parsed enough

end DirectedFlowCutGap.AddressedOriginalWires
