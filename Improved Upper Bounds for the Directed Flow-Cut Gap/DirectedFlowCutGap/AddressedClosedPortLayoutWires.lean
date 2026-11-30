import DirectedFlowCutGap.AddressedClosedPortWires
import DirectedFlowCutGap.AddressedClosedPortLayoutRounding


/-! Both original formats use the measured binary plan and retained
port layout before the all-pairs shortcut computation. -/
namespace DirectedFlowCutGap.AddressedClosedPortLayoutWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedClosedPortLayoutRounding (run run_observe result_paid polynomial_bound)
open AddressedClosedPortLayoutRounding (runFinal runFinal_observe runFinal_result_paid runFinal_polynomial_bound)
open AddressedClosedPortLayoutRounding (runWithSurvivorPreparation runWithSurvivorPreparation_observe
  runWithSurvivorPreparation_accounted runWithSurvivorPreparation_polynomial)
open AddressedBinaryPlanWires (vertexEntry vertexEntry_value vertexEntry_polynomial edgeEntry edgeEntry_value edgeEntry_polynomial)
open scoped NNReal

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedPackedVertexWire.vertexUsing run vertexEntry κ mode source tape

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedPackedEdgeWire.edgeUsing run edgeEntry κ mode source tape

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1=(AddressedClosedPortWires.vertex κ mode source tape).1 := by
  rw [AddressedClosedPortWires.vertex_value,AddressedBinaryPlanWires.vertex_value,AddressedClosedChainWires.vertex_value,
    AddressedCompactFramedWires.vertex_value,AddressedCompactFullWires.vertex_value,AddressedCompactOriginalWires.vertex_value,
    AddressedPackedVertexWire.vertex_value]
  exact AddressedPackedVertexWire.vertexUsing_value run run_observe vertexEntry vertexEntry_value κ mode source tape

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1=(AddressedClosedPortWires.edge κ mode source tape).1 := by
  rw [AddressedClosedPortWires.edge_value,AddressedBinaryPlanWires.edge_value,AddressedClosedChainWires.edge_value,
    AddressedCompactFramedWires.edge_value,AddressedCompactFullWires.edge_value,AddressedCompactOriginalWires.edge_value,
    AddressedPackedEdgeWire.edge_value]
  exact AddressedPackedEdgeWire.edgeUsing_value run run_observe edgeEntry edgeEntry_value κ mode source tape

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ mode source tape, (vertex κ mode source tape).2≤p.eval (source.length+κ) :=
  AddressedPackedVertexWire.vertexUsing_polynomial run result_paid polynomial_bound vertexEntry
    vertexEntry_value vertexEntry_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ mode source tape, (edge κ mode source tape).2≤p.eval (source.length+κ) :=
  AddressedPackedEdgeWire.edgeUsing_polynomial run result_paid polynomial_bound edgeEntry
    edgeEntry_value edgeEntry_polynomial

theorem vertex_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D)≤tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ (used : ℕ) (mask : RetainedGridState.Flags n),
      (vertex κ mode source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used≤EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask)
        {p | p ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  simpa only [vertex_value] using AddressedClosedPortWires.vertex_cut κ mode D source tape parsed enough feasible

theorem edge_cut {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D)≤tape.length)
    (feasible : ∃ w : (Fin n × Fin n) → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {p | p ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ used mask, (edge κ mode source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used≤EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {p | p ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  simpa only [edge_value] using AddressedClosedPortWires.edge_cut κ mode D source tape parsed enough feasible

def vertexFinal (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedPackedVertexWire.vertexUsing runFinal vertexEntry κ mode source tape

def edgeFinal (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedPackedEdgeWire.edgeUsing runFinal edgeEntry κ mode source tape

theorem vertexFinal_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertexFinal κ mode source tape).1=(vertex κ mode source tape).1 :=
  (AddressedPackedVertexWire.vertexUsing_value runFinal runFinal_observe vertexEntry vertexEntry_value κ mode source tape).trans
    (AddressedPackedVertexWire.vertexUsing_value run run_observe vertexEntry vertexEntry_value κ mode source tape).symm

theorem edgeFinal_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeFinal κ mode source tape).1=(edge κ mode source tape).1 :=
  (AddressedPackedEdgeWire.edgeUsing_value runFinal runFinal_observe edgeEntry edgeEntry_value κ mode source tape).trans
    (AddressedPackedEdgeWire.edgeUsing_value run run_observe edgeEntry edgeEntry_value κ mode source tape).symm

theorem vertexFinal_polynomial : ∃ p : Polynomial ℕ, ∀ κ mode source tape,
    (vertexFinal κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedVertexWire.vertexUsing_polynomial runFinal runFinal_result_paid runFinal_polynomial_bound vertexEntry
    vertexEntry_value vertexEntry_polynomial

theorem edgeFinal_polynomial : ∃ p : Polynomial ℕ, ∀ κ mode source tape,
    (edgeFinal κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedEdgeWire.edgeUsing_polynomial runFinal runFinal_result_paid runFinal_polynomial_bound edgeEntry
    edgeEntry_value edgeEntry_polynomial

def vertexWithSurvivorPreparation (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedPackedVertexWire.vertexUsing runWithSurvivorPreparation vertexEntry κ mode source tape

def edgeWithSurvivorPreparation (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedPackedEdgeWire.edgeUsing runWithSurvivorPreparation edgeEntry κ mode source tape

theorem vertexWithSurvivorPreparation_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertexWithSurvivorPreparation κ mode source tape).1=(vertexFinal κ mode source tape).1 :=
  (AddressedPackedVertexWire.vertexUsing_value runWithSurvivorPreparation runWithSurvivorPreparation_observe
    vertexEntry vertexEntry_value κ mode source tape).trans
    (AddressedPackedVertexWire.vertexUsing_value runFinal runFinal_observe vertexEntry vertexEntry_value κ mode source tape).symm

theorem edgeWithSurvivorPreparation_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithSurvivorPreparation κ mode source tape).1=(edgeFinal κ mode source tape).1 :=
  (AddressedPackedEdgeWire.edgeUsing_value runWithSurvivorPreparation runWithSurvivorPreparation_observe
    edgeEntry edgeEntry_value κ mode source tape).trans
    (AddressedPackedEdgeWire.edgeUsing_value runFinal runFinal_observe edgeEntry edgeEntry_value κ mode source tape).symm

theorem vertexWithSurvivorPreparation_polynomial : ∃ p : Polynomial ℕ, ∀ κ mode source tape,
    (vertexWithSurvivorPreparation κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedVertexWire.vertexUsing_polynomial runWithSurvivorPreparation runWithSurvivorPreparation_accounted
    runWithSurvivorPreparation_polynomial vertexEntry vertexEntry_value vertexEntry_polynomial

theorem edgeWithSurvivorPreparation_polynomial : ∃ p : Polynomial ℕ, ∀ κ mode source tape,
    (edgeWithSurvivorPreparation κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedPackedEdgeWire.edgeUsing_polynomial runWithSurvivorPreparation runWithSurvivorPreparation_accounted
    runWithSurvivorPreparation_polynomial edgeEntry edgeEntry_value edgeEntry_polynomial

end DirectedFlowCutGap.AddressedClosedPortLayoutWires
