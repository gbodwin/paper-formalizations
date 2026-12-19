import DirectedFlowCutGap.DirectPlanVertex

/-! Direct observation of the line-graph cover plan and the two edge
roundings. As with the vertex comparison, only the frame is compared. -/
namespace DirectedFlowCutGap.DirectPlanEdge
open BinaryArithmetic (Bits value)
open EncodedVertexAmplification (confidenceExponent)
open PhysicalAmplifiedVertexSolver (runWithPlan)
open PhysicalCoverReader (Plan)
open PairedCutSearch (observeTape Result)
open EncodedEdgeLineInput (Input lineSize)
open PhysicalEdgeSolver (binaryLineInput)
open PhysicalAmplifiedEdgeSolver (model round)
open PhysicalAmplifiedBinaryEdge (lineWithCost)

def prepare {n : ℕ} (D : Input n) := DirectPlanVertex.prepare (binaryLineInput D)

def one {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : Input n) (p : Plan (lineSize n))
    (tape : Bits) : Option (Result (EncodedEdgeSolver.Output n)) :=
  let e := confidenceExponent n κ
  (runWithPlan (binaryLineInput D) (PhysicalAmplifiedEdgeSolver.round D mode)
    (EncodedEdgeSolver.drawBound n) e (e+1) p 0 0 tape).map fun r =>
    ⟨EncodedEdgeSolver.outputFor D r.output,r.suffix,r.roundingAndSelection⟩

private theorem observe {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : Input n)
    (tape : Bits) :
    (one κ mode D (prepare D) tape).map Result.observe =
      observeTape (EncodedEdgeSolver.bitTree κ D (model mode)) tape := by
  obtain ⟨a,b,actual,_,_⟩ := PhysicalSourceReadback.run_eq (binaryLineInput D)
  have eq := PhysicalAmplifiedEdgeSolver.run_observe κ D mode tape
  simp only [PhysicalAmplifiedEdgeSolver.run,PhysicalAmplifiedVertexSolver.run,actual,
    Option.bind_some,runWithPlan,Option.map_map,Function.comp_def,
    PhysicalAmplifiedEdgeSolver.EdgeResult.observe] at eq
  simp only [one,prepare,DirectPlanVertex.prepare,runWithPlan,Option.map_map,Function.comp_def,Result.observe]
  exact eq

def frame {n : ℕ} (κ : ℕ) (D : Input n) (p : Plan (lineSize n)) (tape : Bits) : Option Bits :=
  let pair := PairedCutSearch.run (PhysicalPairedEdge.score (lineWithCost D).1.costs)
    (one κ .mass D p) (one κ .size D p) tape
  pair.map fun r => (MeasuredPairedOutputCodec.edge ⟨n,r.output,r.suffix⟩).1

theorem exact_bytes {n : ℕ} (s k : Bits) (D : EncodedEdgeInput.Input n)
    (parsed : EncodedEdgeInput.parse s = some ⟨n,D⟩) (tape : Bits) :
    let data := EncodedEdgeInput.decodeInput D
    frame (value k) data (prepare data) tape = (CompactBinarySolver.edge s k tape).1 := by
  let data := EncodedEdgeInput.decodeInput D
  rw [(CompactBinarySolver.outputs s k tape).2,(CompactCanonicalOutput.exact_bytes _ s tape).2,
      AddressedPairedEdge.run_observe _ D s tape parsed]
  have paired := PairedCutSearch.run_observe (PhysicalPairedEdge.score (lineWithCost data).1.costs)
    _ _ _ _ (observe (value k) .mass data) (observe (value k) .size data) tape
  change _ = observeTape (PhysicalPairedEdge.tree (value k) data) tape at paired
  rw [← paired]
  simp only [frame,Option.map_map,Function.comp_def,Result.observe,data]

end DirectedFlowCutGap.DirectPlanEdge
