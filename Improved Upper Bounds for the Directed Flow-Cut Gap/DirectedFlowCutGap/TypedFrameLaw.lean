import DirectedFlowCutGap.TypedFramePacked

/-! Complete literal-frame outcomes, unread tape, ideal law and uniform
fractional-comparator guarantees for the charged paired solvers. -/
namespace DirectedFlowCutGap.TypedFrameLaw
open BinaryArithmetic (Bits)
open MeasuredPairedCutSearch (unpack)
open TypedFramePacked (vertex edge)
open FiniteDrawTrees FiniteAmplification
open scoped NNReal

namespace Vertex

theorem value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1.bind MeasuredPairedOutputCodec.readVertex =
      (AddressedPairedVertex.run κ source tape).1 := by
  rw [(TypedFramePacked.decoded κ source tape).1]
  exact (((ValidatedOriginalWires.vertexWithWrittenInstructionRom_refines κ source tape).1.trans
    (ValidatedOriginalWires.vertexWithInstructionRom_refines κ source tape).1).trans
    (ValidatedOriginalWires.vertexWithMachineRows_value κ source tape)).trans
    ((CheckedOriginalWires.vertex_value κ source tape).trans
      (AddressedSharedPairedWires.vertex_refines κ source tape).1)

theorem complete {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) (enough : PhysicalPairedVertex.tapeBudget κ D≤tape.length) :
    ∃ frame out used, (vertex κ source tape).1 = some frame ∧
      MeasuredPairedOutputCodec.readVertex frame = some ⟨n,out,tape.drop used⟩ ∧
      used≤PhysicalPairedVertex.tapeBudget κ D ∧ EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  obtain ⟨out,used,found,len,valid⟩ := AddressedPairedVertex.complete κ D source tape parsed enough
  obtain ⟨frame,eq,read⟩ := Option.bind_eq_some_iff.mp ((value κ source tape).trans found)
  exact ⟨frame,out,used,eq,read,len,valid⟩

def tapeOutput (n κ : ℕ) (source tape : Bits) : Option (EncodedVertexSolver.Output n) :=
  (((vertex κ source tape).1.bind MeasuredPairedOutputCodec.readVertex).bind (unpack n)).map Prod.fst

theorem tape_eq (n κ : ℕ) (source : Bits) :
    tapeOutput n κ source = AddressedPairedVertex.tapeOutput n κ source := by
  funext tape
  simp only [tapeOutput,value,AddressedPairedVertex.tapeOutput]

theorem fairTape {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits)
    (parsed : EncodedVertexInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (tapeOutput n κ source)=
      (ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simp only [tape_eq]
  exact AddressedPairedVertex.fairTape κ D source parsed

theorem approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source : Bits) (w : Fin n → ℝ≥0),
        EncodedVertexInput.parse source=some ⟨n,D⟩ →
        let G := BinaryFractionalGuesses.decodeInput D
        IsFractionalCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map (tapeOutput n κ source))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalWeight w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedCost (EncodedVertexSolver.capacity G) w : ℝ) < EncodedVertexSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  simp only [tape_eq]
  exact AddressedPairedVertex.approximation_uniform

end Vertex

namespace Edge

theorem value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (AddressedPairedEdge.run κ source tape).1 := by
  rw [(TypedFramePacked.decoded κ source tape).2]
  exact (((ValidatedOriginalWires.edgeWithWrittenInstructionRom_refines κ source tape).1.trans
    (ValidatedOriginalWires.edgeWithInstructionRom_refines κ source tape).1).trans
    (ValidatedOriginalWires.edgeWithMachineRows_value κ source tape)).trans
    ((CheckedOriginalWires.edge_value κ source tape).trans
      (AddressedSharedPairedWires.edge_refines κ source tape).1)

theorem complete {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ frame out used, (edge κ source tape).1 = some frame ∧
      MeasuredPairedOutputCodec.readEdge frame = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  obtain ⟨out,used,found,len,valid⟩ := AddressedPairedEdge.complete κ D source tape parsed enough
  obtain ⟨frame,eq,read⟩ := Option.bind_eq_some_iff.mp ((value κ source tape).trans found)
  exact ⟨frame,out,used,eq,read,len,valid⟩

def tapeOutput (n κ : ℕ) (source tape : Bits) : Option (EncodedEdgeSolver.Output n) :=
  (((edge κ source tape).1.bind MeasuredPairedOutputCodec.readEdge).bind (unpack n)).map Prod.fst

theorem tape_eq (n κ : ℕ) (source : Bits) :
    tapeOutput n κ source = AddressedPairedEdge.tapeOutput n κ source := by
  funext tape
  simp only [tapeOutput,value,AddressedPairedEdge.tapeOutput]

theorem fairTape {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
        (tapeOutput n κ source)=(ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simp only [tape_eq]
  exact AddressedPairedEdge.fairTape κ D source parsed

theorem approximation_uniform :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ (n κ : ℕ) (D : EncodedEdgeInput.Input n) (source : Bits) (w : EncodedEdgeGadget.Pair n → ℝ≥0),
        EncodedEdgeInput.parse source=some ⟨n,D⟩ →
        let G := EncodedEdgeInput.decodeInput D
        IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ G)).map (tapeOutput n κ source))
          (fun out => out.elim False (fun a =>
            C*min ((n : ℝ)^ε*(totalEdgeWeight G.graph w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedEdgeCost G.graph G.cost w : ℝ) < EncodedEdgeSolver.outputPrice G a)) ≤
          ((max 1 n : ℕ) : ℝ)^(-(κ : ℝ)) := by
  simp only [tape_eq]
  exact AddressedPairedEdge.approximation_uniform

end Edge

end DirectedFlowCutGap.TypedFrameLaw
