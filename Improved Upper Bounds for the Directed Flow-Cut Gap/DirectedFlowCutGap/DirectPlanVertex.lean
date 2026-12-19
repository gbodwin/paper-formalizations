import DirectedFlowCutGap.CompactBinarySolver

/-! A reference evaluator for the output bytes on finite tapes. Construct
the fractional plan once and share it across both modes. This comparison
ignores all cost fields and makes no machine running-time claim. -/
namespace DirectedFlowCutGap.DirectPlanVertex
open BinaryArithmetic (Bits value)
open EncodedVertexAmplification
open PhysicalAmplifiedVertexSolver (runWithPlan)
open PhysicalCoverReader (Plan)
open PairedCutSearch (observeTape Result)
open BinaryFractionalGuesses (Input)

def prepare {n : ℕ} (D : Input n) := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1

def one {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : Input n) (p : Plan n)
    (tape : Bits) : Option (Result (EncodedVertexSolver.Output n)) :=
  let e := confidenceExponent n κ
  let round := match mode with
    | .mass => @PhysicalVertexRounding.weighted n
    | .size => @PhysicalVertexRounding.size n
  (runWithPlan D round (roundDrawBound n) e (e+1) p 0 0 tape).map fun r =>
    ⟨r.output,r.suffix,r.roundingAndSelection⟩

private theorem observe {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : Input n)
    (tape : Bits) :
    (one κ mode D (prepare D) tape).map Result.observe =
      observeTape (polynomialBitTree κ (BinaryFractionalGuesses.decodeInput D)
        (ChargedVertexModes.round n mode)) tape := by
  obtain ⟨a,b,actual,_,_⟩ := PhysicalSourceReadback.run_eq D
  have eq := PhysicalAmplifiedVertexSolver.vertex_observe κ mode D tape
  simp only [PhysicalAmplifiedVertexSolver.vertex,PhysicalAmplifiedVertexSolver.run,actual,
    Option.bind_some,runWithPlan,Option.map_map,Function.comp_def,
    PhysicalAmplifiedVertexSolver.Result.observe] at eq
  simp only [one,prepare,runWithPlan,Option.map_map,Function.comp_def,Result.observe]
  exact eq

def frame {n : ℕ} (κ : ℕ) (D : Input n) (p : Plan n) (tape : Bits) : Option Bits :=
  let pair := PairedCutSearch.run (BinaryCutPriceSelection.cutScore D.costs)
    (one κ .mass D p) (one κ .size D p) tape
  pair.map fun r => (MeasuredPairedOutputCodec.vertex ⟨n,r.output,r.suffix⟩).1

theorem exact_bytes {n : ℕ} (s k : Bits) (D : Input n)
    (parsed : EncodedVertexInput.parse s = some ⟨n,D⟩) (tape : Bits) :
    frame (value k) D (prepare D) tape = (CompactBinarySolver.vertex s k tape).1 := by
  rw [(CompactBinarySolver.outputs s k tape).1,(CompactCanonicalOutput.exact_bytes _ s tape).1,
      AddressedPairedVertex.run_observe _ D s tape parsed]
  have paired := PairedCutSearch.run_observe (BinaryCutPriceSelection.cutScore D.costs)
    _ _ _ _ (observe (value k) .mass D) (observe (value k) .size D) tape
  change _ = observeTape (PhysicalPairedVertex.tree (value k) D) tape at paired
  rw [← paired]
  simp only [frame,Option.map_map,Function.comp_def,Result.observe]

end DirectedFlowCutGap.DirectPlanVertex
