import DirectedFlowCutGap.AddressedPlanAmplification
import DirectedFlowCutGap.AddressedEdgeAmplification

/-! The addressed setup, cover-row and sample implementations retain the
reference observation for any sound, accounted rounding implementation. -/
namespace DirectedFlowCutGap.AddressedArithmeticRoundObservation

open BinaryArithmetic (Bits)
open AddressedVertexRounding (Runner)
open AddressedPlanAmplification
open PhysicalAmplifiedVertexSolver (Result)
open BinaryRational (StoredBounded)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem vertex (round : Runner) (sound : Runner.Sound round) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) {n width : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithMachineCoverArithmetic round κ mode D plan tape positive fields).1.map Result.observe =
      (PaidFramedVertexWire.run κ mode D tape).1.map Result.observe := by
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  obtain ⟨_,frameWork⟩ := vertexWithAddressedFrames_polynomial round accounted bounded
  obtain ⟨_,frames⟩ := vertexWithAddressedFrames_refines round accounted bounded
  obtain ⟨_,sampleFrames⟩ := vertexWithAddressedSampleFrames_refines round accounted bounded
  obtain ⟨_,live⟩ := vertexWithLiveSampleStorage_refines round accounted bounded
  obtain ⟨_,shared⟩ := vertexWithSharedLiveStorage_refines round accounted bounded
  obtain ⟨_,restored⟩ := vertexWithStreamedSampleRestoration_refines round accounted bounded
  have scalar := (vertexWithMachineCoverArithmetic_refines round κ mode D plan tape positive fields).1
  have draws := (vertexWithMachineCoverDraws_refines round κ mode D plan tape positive fields).1
  have rows := (vertexWithMachineCoverRows_refines round κ mode D plan tape positive fields accounted
    (fun bits => frameWork κ mode D bits)).1
  have ordered := (vertexWithMachineSampleOrder_refines round κ mode D plan tape positive fields).1
  have prices := vertexWithMachinePriceSums_observe round κ mode D plan tape positive fields
  have readback := (vertexWithChargedSampleReadback_refines round κ mode D plan tape).1
  have toReference := (restored κ mode D tape).1.trans (readback.trans
    ((shared κ mode D tape).1.trans ((live κ mode D tape).1.trans
      ((sampleFrames κ mode D tape).1.trans (frames κ mode D tape).1))))
  exact (congrArg (Option.map Result.observe) (scalar.trans draws)).trans
    (rows.trans (ordered.trans (prices.trans ((congrArg (Option.map Result.observe) toReference).trans
      (vertexWithRounding_observe round sound κ mode D tape)))))

open AddressedEdgeAmplification EncodedEdgeLineInput
open PaidDirectEdgeWire (continueWithPlanWithAddressedFrames continueWithPlanWithMachineCoverRows_refines
  continueWithPlanWithMachineCoverDraws_refines continueWithPlanWithMachineCoverArithmetic
  continueWithPlanWithMachineCoverArithmetic_refines continueWithPlanWithMachineSampleOrder_refines)
open PhysicalAmplifiedBinaryEdge (lineWithCost)
open PhysicalAmplifiedEdgeSolver (EdgeResult)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem edge (round : Runner) (sound : Runner.Sound round) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) {n width : ℕ} (κ : ℕ)
    (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) (positive : 1 ≤ width)
    (pricesFit : ∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ width ∧ D.costs[u.val][v.val].den.size ≤ width)
    (fields : ∀ i, StoredBounded (BinaryFractionalRows.get (lineWithCost D).1.costs i) width) :
    let line := (lineWithCost D).1
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    (continueWithPlanWithMachineCoverArithmetic round κ D mode line plan tape positive fields).1.map EdgeResult.observe =
      (PaidDirectEdgeWire.run κ D mode tape).1.map EdgeResult.observe := by
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  obtain ⟨p,frameWork⟩ := edgeWithAddressedFrames_polynomial round accounted bounded
  obtain ⟨_,frames⟩ := edgeWithAddressedFrames_refines round accounted bounded
  obtain ⟨_,sampleFrames⟩ := edgeWithAddressedSampleFrames_refines round accounted bounded
  obtain ⟨_,live⟩ := edgeWithLiveSampleStorage_refines round accounted bounded
  obtain ⟨_,shared⟩ := edgeWithSharedLiveStorage_refines round accounted bounded
  obtain ⟨_,restored⟩ := edgeWithStreamedSampleRestoration_refines round accounted bounded
  have priorPaid (bits : Bits) :
      (continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ p.eval (n+D.demands.length+width+κ) :=
    frameWork κ D mode bits positive pricesFit
  have scalar := (continueWithPlanWithMachineCoverArithmetic_refines round κ D mode line plan tape positive fields).1
  have draws := (continueWithPlanWithMachineCoverDraws_refines round κ D mode line plan tape positive fields).1
  have rows := (continueWithPlanWithMachineCoverRows_refines round κ D mode line plan tape positive fields
    (fun selected T input bits _ seen => accounted selected T input bits seen) priorPaid).1
  have ordered := (continueWithPlanWithMachineSampleOrder_refines round κ D mode line plan tape positive fields).1
  have prices := edgeWithMachinePriceSums_observe round κ D mode line plan tape positive fields
  have readback := (edgeWithChargedSampleReadback_refines round κ D mode line plan tape).1
  have toReference := (restored κ D mode tape positive pricesFit).1.trans (readback.trans
    ((shared κ D mode tape positive pricesFit).1.trans ((live κ D mode tape positive pricesFit).1.trans
      ((sampleFrames κ D mode tape positive pricesFit).1.trans (frames κ D mode tape positive pricesFit).1))))
  exact scalar.trans (draws.trans (rows.trans (ordered.trans
    (prices.trans ((congrArg (Option.map EdgeResult.observe) toReference).trans
      (edgeWithRounding_observe round sound κ D mode tape))))))

end DirectedFlowCutGap.AddressedArithmeticRoundObservation
