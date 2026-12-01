import DirectedFlowCutGap.AddressedSampleFramePairedWires

/-! Cut validity and price bounds for the original entries with computed
comparison controls and the addressed projection runner. -/
namespace DirectedFlowCutGap.AddressedProjectionSourceValidity

open scoped NNReal
open BinaryArithmetic (Bits)
open AddressedSampleFramePairedWires
open FiniteAmplification (probability)

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertexWithProjectionSourceControls κ source tape).1 = (AddressedBinaryPairedWires.vertex κ source tape).1 := by
  obtain ⟨_,coverRows⟩ := vertexWithMachineCoverRows_refines
  obtain ⟨_,streamed⟩ := vertexWithStreamedSampleRestoration_refines
  obtain ⟨_,shared⟩ := vertexWithSharedLiveStorage_refines
  obtain ⟨_,live⟩ := vertexWithLiveSampleStorage_refines
  calc
    _ = _ := (vertexWithProjectionSourceControls_refines κ source tape).1
    _ = _ := vertexWithCompactProjectionArithmetic_value κ source tape
    _ = _ := (vertexWithCompactMachineCoverArithmetic_refines κ source tape).1
    _ = _ := (vertexWithMachineCoverArithmetic_refines κ source tape).1
    _ = _ := (vertexWithMachineCoverDraws_refines κ source tape).1
    _ = _ := (coverRows κ source tape).1
    _ = _ := (vertexWithMachineSampleComparisons_refines κ source tape).1
    _ = _ := vertexWithMachineSampleScoring_value κ source tape
    _ = _ := (vertexWithMachineRowScoring_refines κ source tape).1
    _ = _ := (streamed κ source tape).1
    _ = _ := (vertexWithChargedSampleReadback_refines κ source tape).1
    _ = _ := (shared κ source tape).1
    _ = _ := (live κ source tape).1
    _ = _ := vertexWithAddressedScore_value κ source tape

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edgeWithProjectionSourceControls κ source tape).1 = (AddressedBinaryPairedWires.edge κ source tape).1 := by
  obtain ⟨_,coverRows⟩ := edgeWithMachineCoverRows_refines
  obtain ⟨_,streamed⟩ := edgeWithStreamedSampleRestoration_refines
  obtain ⟨_,shared⟩ := edgeWithSharedLiveStorage_refines
  obtain ⟨_,live⟩ := edgeWithLiveSampleStorage_refines
  calc
    _ = _ := (edgeWithProjectionSourceControls_refines κ source tape).1
    _ = _ := edgeWithCompactProjectionArithmetic_value κ source tape
    _ = _ := (edgeWithCompactMachineCoverArithmetic_refines κ source tape).1
    _ = _ := (edgeWithMachineCoverArithmetic_refines κ source tape).1
    _ = _ := (edgeWithMachineCoverDraws_refines κ source tape).1
    _ = _ := (coverRows κ source tape).1
    _ = _ := (edgeWithMachineSampleComparisons_refines κ source tape).1
    _ = _ := edgeWithMachineSampleScoring_value κ source tape
    _ = _ := (edgeWithMachineRowScoring_refines κ source tape).1
    _ = _ := (streamed κ source tape).1
    _ = _ := (edgeWithChargedSampleReadback_refines κ source tape).1
    _ = _ := (shared κ source tape).1
    _ = _ := (live κ source tape).1
    _ = _ := edgeWithAddressedScore_value κ source tape

theorem vertex_cut {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) (enough : PhysicalPairedVertex.tapeBudget κ D ≤ tape.length)
    (feasible : ∃ w : Fin n → ℝ≥0, IsFractionalCut (BinaryFractionalGuesses.decodeInput D).graph w
      {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands}) :
    ∃ used mask, (vertexWithProjectionSourceControls κ source tape).1 = some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedVertex.tapeBudget κ D ∧
      IsIntegralCut (BinaryFractionalGuesses.decodeInput D).graph (EncodedUnitCostReplication.selectedSet mask)
        {d | d ∈ (BinaryFractionalGuesses.decodeInput D).demands} := by
  simpa only [vertex_value] using AddressedBinaryPairedWires.vertex_cut κ D source tape parsed enough feasible

theorem edge_cut {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length)
    (feasible : ∃ w : EncodedEdgeGadget.Pair n → ℝ≥0, IsFractionalEdgeCut (EncodedEdgeInput.decodeInput D).graph w
      {d | d ∈ (EncodedEdgeInput.decodeInput D).demands}) :
    ∃ used mask, (edgeWithProjectionSourceControls κ source tape).1 = some ⟨n,.cut mask,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeRounding.selectedEdges mask ⊆ graphEdges (EncodedEdgeInput.decodeInput D).graph ∧
      IsIntegralEdgeCut (EncodedEdgeInput.decodeInput D).graph (EncodedEdgeRounding.selectedEdges mask)
        {d | d ∈ (EncodedEdgeInput.decodeInput D).demands} := by
  simpa only [edge_value] using AddressedBinaryPairedWires.edge_cut κ D source tape parsed enough feasible

theorem vertex_approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits) (w : Fin n → ℝ≥0),
        EncodedVertexInput.parse source = some ⟨n,D⟩ →
        let G := BinaryFractionalGuesses.decodeInput D
        IsFractionalCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
          (fun tape => ((vertexWithProjectionSourceControls κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalWeight w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedCost (EncodedVertexSolver.capacity G) w : ℝ) < EncodedVertexSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  intro ε positive
  obtain ⟨C,Cpositive,bound⟩ := PhysicalPairedVertex.approximation_uniform ε positive
  refine ⟨C,Cpositive,?_⟩
  intro n κ D source w parsed G feasible
  rw [vertexWithProjectionSourceControls_fairTape κ D source parsed,MeasuredPairedCutSearch.optional_probability]
  exact bound n κ D w feasible

theorem edge_approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits) (w : EncodedEdgeGadget.Pair n → ℝ≥0),
        EncodedEdgeInput.parse source = some ⟨n,D⟩ →
        let G := EncodedEdgeInput.decodeInput D
        IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ G)).map
          (fun tape => ((edgeWithProjectionSourceControls κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalEdgeWeight G.graph w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedEdgeCost G.graph G.cost w : ℝ) < EncodedEdgeSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  intro ε positive
  obtain ⟨C,Cpositive,bound⟩ := PhysicalPairedEdge.approximation_uniform ε positive
  refine ⟨C,Cpositive,?_⟩
  intro n κ D source w parsed G feasible
  rw [edgeWithProjectionSourceControls_fairTape κ D source parsed,MeasuredPairedCutSearch.optional_probability]
  exact bound n κ G w feasible

end DirectedFlowCutGap.AddressedProjectionSourceValidity
