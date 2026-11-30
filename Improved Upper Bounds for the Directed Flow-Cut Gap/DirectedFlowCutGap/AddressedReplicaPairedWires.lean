import DirectedFlowCutGap.AddressedSurvivorPairedWires
import DirectedFlowCutGap.AddressedMeasuredReplicaRounding

/-! Both original input formats use the shared binary fractional plan, measured
cost replication, and the measured heavy residual in the size mode. -/
namespace DirectedFlowCutGap.AddressedReplicaPairedWires

open BinaryArithmetic Polynomial FiniteDrawTrees
open FiniteAmplification (probability)
open PhysicalCoverAccess (Read)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedMeasuredReplicaRounding (run run_observe run_accounted run_polynomial)
open AddressedBinaryPlanWires (vertexEntry edgeEntry vertexEntry_value edgeEntry_value
  vertexEntry_polynomial edgeEntry_polynomial)
open scoped NNReal

open AddressedVertexRounding (Runner)

def vertexUsing (round : Runner) (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsingRounding round vertexEntry κ source tape

def edgeUsing (round : Runner) (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsingRounding round edgeEntry κ source tape

private theorem vertexUsing_refines (round : Runner) (sound : Runner.Sound round)
    (accounted : Runner.Accounted round) (work : Runner.PolynomialWork round) :
    ∃ p : Polynomial ℕ, ∀ κ source tape,
      (vertexUsing round κ source tape).1=(AddressedBinaryPairedWires.vertex κ source tape).1 ∧
      (vertexUsing round κ source tape).2 ≤ (AddressedBinaryPairedWires.vertex κ source tape).2+
        p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨p,bound⟩ := AddressedPackedVertexWire.vertexUsing_polynomial round accounted work
    vertexEntry vertexEntry_value vertexEntry_polynomial
  exact ⟨p,AddressedSharedPairedWires.vertexUsingRounding_refines round sound vertexEntry vertexEntry_value p bound⟩

private theorem edgeUsing_refines (round : Runner) (sound : Runner.Sound round)
    (accounted : Runner.Accounted round) (work : Runner.PolynomialWork round) :
    ∃ p : Polynomial ℕ, ∀ κ source tape,
      (edgeUsing round κ source tape).1=(AddressedBinaryPairedWires.edge κ source tape).1 ∧
      (edgeUsing round κ source tape).2 ≤ (AddressedBinaryPairedWires.edge κ source tape).2+
        p.eval (source.length+κ)+p.eval (source.length+κ) := by
  obtain ⟨p,bound⟩ := AddressedPackedEdgeWire.edgeUsing_polynomial round accounted work
    edgeEntry edgeEntry_value edgeEntry_polynomial
  exact ⟨p,AddressedSharedPairedWires.edgeUsingRounding_refines round sound edgeEntry edgeEntry_value p bound⟩

theorem vertexUsing_value (round : Runner) (sound : Runner.Sound round)
    (accounted : Runner.Accounted round) (work : Runner.PolynomialWork round) (κ : ℕ) (source tape : Bits) :
    (vertexUsing round κ source tape).1=(AddressedSurvivorPairedWires.vertex κ source tape).1 := by
  obtain ⟨_,compare⟩ := vertexUsing_refines round sound accounted work
  exact (compare κ source tape).1.trans (AddressedSurvivorPairedWires.vertex_value κ source tape).symm

theorem edgeUsing_value (round : Runner) (sound : Runner.Sound round)
    (accounted : Runner.Accounted round) (work : Runner.PolynomialWork round) (κ : ℕ) (source tape : Bits) :
    (edgeUsing round κ source tape).1=(AddressedSurvivorPairedWires.edge κ source tape).1 := by
  obtain ⟨_,compare⟩ := edgeUsing_refines round sound accounted work
  exact (compare κ source tape).1.trans (AddressedSurvivorPairedWires.edge_value κ source tape).symm

theorem vertexUsing_polynomial (round : Runner) (sound : Runner.Sound round)
    (accounted : Runner.Accounted round) (work : Runner.PolynomialWork round) :
    ∃ p : Polynomial ℕ, ∀ κ source tape, (vertexUsing round κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,compare⟩ := vertexUsing_refines round sound accounted work
  obtain ⟨reference,prior⟩ := AddressedBinaryPairedWires.vertex_polynomial
  refine ⟨reference+p+p,fun κ source tape => ?_⟩
  rw [eval_add,eval_add]
  exact (compare κ source tape).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (prior κ source tape) _) _)

theorem edgeUsing_polynomial (round : Runner) (sound : Runner.Sound round)
    (accounted : Runner.Accounted round) (work : Runner.PolynomialWork round) :
    ∃ p : Polynomial ℕ, ∀ κ source tape, (edgeUsing round κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨p,compare⟩ := edgeUsing_refines round sound accounted work
  obtain ⟨reference,prior⟩ := AddressedBinaryPairedWires.edge_polynomial
  refine ⟨reference+p+p,fun κ source tape => ?_⟩
  rw [eval_add,eval_add]
  exact (compare κ source tape).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (prior κ source tape) _) _)

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput := vertexUsing run κ source tape
def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput := edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedSurvivorPairedWires.vertex κ source tape).1 :=
  vertexUsing_value run run_observe run_accounted run_polynomial κ source tape

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedSurvivorPairedWires.edge κ source tape).1 :=
  edgeUsing_value run run_observe run_accounted run_polynomial κ source tape

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  edgeUsing_polynomial run run_observe run_accounted run_polynomial

def vertexTapeOutput (n κ : ℕ) (source tape : Bits) : Option (EncodedVertexSolver.Output n) :=
  ((vertex κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst

def edgeTapeOutput (n κ : ℕ) (source tape : Bits) : Option (EncodedEdgeSolver.Output n) :=
  ((edge κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst

theorem vertexTapeOutput_value (n κ : ℕ) (source : Bits) :
    vertexTapeOutput n κ source=AddressedSurvivorPairedWires.vertexTapeOutput n κ source := by
  funext tape
  simp only [vertexTapeOutput,vertex_value,AddressedSurvivorPairedWires.vertexTapeOutput]

theorem edgeTapeOutput_value (n κ : ℕ) (source : Bits) :
    edgeTapeOutput n κ source=AddressedSurvivorPairedWires.edgeTapeOutput n κ source := by
  funext tape
  simp only [edgeTapeOutput,edge_value,AddressedSurvivorPairedWires.edgeTapeOutput]

theorem vertex_fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (vertexTapeOutput n κ source) =
      (ideal (PhysicalPairedVertex.tree κ D)).map some := by
  rw [vertexTapeOutput_value]
  exact AddressedSurvivorPairedWires.vertex_fairTape κ D source parsed

theorem edge_fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (edgeTapeOutput n κ source) =
      (ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  rw [edgeTapeOutput_value]
  exact AddressedSurvivorPairedWires.edge_fairTape κ D source parsed

theorem vertex_cut {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) (enough : PhysicalPairedVertex.tapeBudget κ D ≤ tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ used mask, (vertex κ source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedVertex.tapeBudget κ D ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask)
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  simpa only [vertex_value] using AddressedSurvivorPairedWires.vertex_cut κ D source tape parsed enough feasible

theorem edge_cut {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : EncodedEdgeGadget.Pair n → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ used mask, (edge κ source tape).1=some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  simpa only [edge_value] using AddressedSurvivorPairedWires.edge_cut κ D source tape parsed enough feasible

theorem vertex_approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits) (w : Fin n → ℝ≥0),
        EncodedVertexInput.parse source=some ⟨n,D⟩ →
        let G := BinaryFractionalGuesses.decodeInput D
        IsFractionalCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (vertexTapeOutput n κ source))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalWeight w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedCost (EncodedVertexSolver.capacity G) w : ℝ) < EncodedVertexSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  simpa only [vertexTapeOutput_value] using AddressedSurvivorPairedWires.vertex_approximation_uniform

theorem edge_approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits) (w : EncodedEdgeGadget.Pair n → ℝ≥0),
        EncodedEdgeInput.parse source=some ⟨n,D⟩ →
        let G := EncodedEdgeInput.decodeInput D
        IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ G)).map (edgeTapeOutput n κ source))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalEdgeWeight G.graph w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedEdgeCost G.graph G.cost w : ℝ) < EncodedEdgeSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  simpa only [edgeTapeOutput_value] using AddressedSurvivorPairedWires.edge_approximation_uniform

open AddressedMeasuredReplicaRounding (runWithAddressedHeavy runWithAddressedHeavy_observe
  runWithAddressedHeavy_accounted runWithAddressedHeavy_polynomial)

def vertexWithAddressedHeavy (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  vertexUsing runWithAddressedHeavy κ source tape

def edgeWithAddressedHeavy (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  edgeUsing runWithAddressedHeavy κ source tape

theorem vertexWithAddressedHeavy_value (κ : ℕ) (source tape : Bits) :
    (vertexWithAddressedHeavy κ source tape).1=(vertex κ source tape).1 :=
  (vertexUsing_value runWithAddressedHeavy runWithAddressedHeavy_observe runWithAddressedHeavy_accounted
    runWithAddressedHeavy_polynomial κ source tape).trans (vertex_value κ source tape).symm

theorem edgeWithAddressedHeavy_value (κ : ℕ) (source tape : Bits) :
    (edgeWithAddressedHeavy κ source tape).1=(edge κ source tape).1 :=
  (edgeUsing_value runWithAddressedHeavy runWithAddressedHeavy_observe runWithAddressedHeavy_accounted
    runWithAddressedHeavy_polynomial κ source tape).trans (edge_value κ source tape).symm

theorem vertexWithAddressedHeavy_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (vertexWithAddressedHeavy κ source tape).2 ≤ p.eval (source.length+κ) :=
  vertexUsing_polynomial runWithAddressedHeavy runWithAddressedHeavy_observe runWithAddressedHeavy_accounted
    runWithAddressedHeavy_polynomial

theorem edgeWithAddressedHeavy_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape,
    (edgeWithAddressedHeavy κ source tape).2 ≤ p.eval (source.length+κ) :=
  edgeUsing_polynomial runWithAddressedHeavy runWithAddressedHeavy_observe runWithAddressedHeavy_accounted
    runWithAddressedHeavy_polynomial

end DirectedFlowCutGap.AddressedReplicaPairedWires
