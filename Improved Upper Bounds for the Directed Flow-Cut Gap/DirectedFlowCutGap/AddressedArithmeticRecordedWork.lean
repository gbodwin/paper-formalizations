import DirectedFlowCutGap.AddressedPlanAmplification
import DirectedFlowCutGap.AddressedEdgeAmplification

/-! Recorded work of the typed fixed-arithmetic entries. The bounds apply to a
rounding implementation that accounts for its returned work and has a polynomial
recorded-work bound. -/
namespace DirectedFlowCutGap.AddressedArithmeticRecordedWork

open BinaryArithmetic (Bits)
open BinaryRational (StoredBounded)
open AddressedVertexRounding (Runner)
open AddressedPlanAmplification
open Polynomial
open PhysicalIntegerRoundingCost (eval_mono)
open PhysicalSolverCostEnvelope (vertexSize rowEnvelope rowLimit_le exponent_le)
open PaidVertexAmplification (machineSampleComparisonBudget machineSampleComparisonBudget_eval
  machineSampleComparisonBudget_mono machineCoverRowsAndComparisonsBudget
  machineCoverRowsAndComparisonsBudget_eval machineCoverRowsAndComparisonsBudget_mono)
open BinarySolverOuterControls (machineDrawsExtra machineDrawsExtra_eval machineDrawsExtra_mono
  machineArithmeticExtra machineArithmeticExtra_eval machineArithmeticExtra_mono)

private theorem rowCount_le {n width N W : ℕ} (D : BinaryFractionalGuesses.Input n)
    (dimension : n ≤ N) (bitWidth : width ≤ W)
    (fits : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    ChargedPhysicalVertexSolver.rowsCount (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) ≤
      2*W+2*N+3 := by
  apply (ChargedPhysicalVertexSolver.rowsCount_le D).trans
  apply (rowLimit_le D fits).trans
  unfold rowEnvelope
  gcongr

private theorem confidence_le {n κ size : ℕ} (dimension : n ≤ size) (confidence : κ ≤ size) :
    EncodedVertexAmplification.confidenceExponent n κ ≤ (size+2)*size :=
  (exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right dimension 2) confidence)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem vertex (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ {n width : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithMachineCoverArithmetic round κ mode D plan tape positive fields).2 ≤ p.eval (vertexSize D κ+width) := by
  obtain ⟨base,frames⟩ := vertexWithAddressedFrames_polynomial round accounted bounded
  obtain ⟨sampleCost,sampleFrames⟩ := vertexWithAddressedSampleFrames_refines round accounted bounded
  obtain ⟨liveCost,live⟩ := vertexWithLiveSampleStorage_refines round accounted bounded
  obtain ⟨sharedCost,shared⟩ := vertexWithSharedLiveStorage_refines round accounted bounded
  obtain ⟨restoreCost,restored⟩ := vertexWithStreamedSampleRestoration_refines round accounted bounded
  obtain ⟨priceCost,prices⟩ := vertexWithMachinePriceSums_work_le round accounted bounded
  let priced := base+sampleCost+liveCost+sharedCost+sampleReadbackEnvelope+restoreCost+priceCost
  let compared := machineSampleComparisonBudget X X ((X+2)*X) priced
  let covered := machineCoverRowsAndComparisonsBudget X X (2*X+2*X+3) ((X+2)*X+1) base
  refine ⟨priced+compared+covered+machineDrawsExtra X+machineArithmeticExtra X X,?_⟩
  intro n width κ mode D tape positive fields
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let y := vertexSize D κ+width
  have originalSize : vertexSize D κ ≤ y := Nat.le_add_right _ _
  have dimension : n ≤ y := by dsimp only [y,vertexSize]; omega
  have bitWidth : width ≤ y := Nat.le_add_left _ _
  have confidence : κ ≤ y := by dsimp only [y,vertexSize]; omega
  have readbackSize : n+κ ≤ y := by dsimp only [y,vertexSize]; omega
  have framedPaid (bits : Bits) :
      (vertexWithAddressedFrames round κ mode D plan bits).2 ≤ base.eval y :=
    (frames κ mode D bits).trans (eval_mono base originalSize)
  have pricedPaid : (vertexWithMachinePriceSums round κ mode D width plan tape).2 ≤ priced.eval y := by
    have sample := (sampleFrames κ mode D tape).2
    have stored := (live κ mode D tape).2
    have sharedStorage := (shared κ mode D tape).2
    have read := (vertexWithChargedSampleReadback_refines round κ mode D plan tape).2
    have restore := (restored κ mode D tape).2
    have pricedStep := prices κ mode D width tape positive fields
    have total := framedPaid tape
    have sampleCap := eval_mono sampleCost originalSize
    have liveCap := eval_mono liveCost originalSize
    have sharedCap := eval_mono sharedCost originalSize
    have readCap := eval_mono sampleReadbackEnvelope readbackSize
    have restoreCap := eval_mono restoreCost originalSize
    change (vertexWithAddressedSampleFrames round κ mode D plan tape).2 ≤
      (vertexWithAddressedFrames round κ mode D plan tape).2+sampleCost.eval (vertexSize D κ) at sample
    change (vertexWithLiveSampleStorage round κ mode D plan tape).2 ≤
      (vertexWithAddressedSampleFrames round κ mode D plan tape).2+liveCost.eval (vertexSize D κ) at stored
    change (vertexWithSharedLiveStorage round κ mode D plan tape).2 ≤
      (vertexWithLiveSampleStorage round κ mode D plan tape).2+sharedCost.eval (vertexSize D κ) at sharedStorage
    change (vertexWithStreamedSampleRestoration round κ mode D plan tape).2 ≤
      (vertexWithChargedSampleReadback round κ mode D plan tape).2+restoreCost.eval (vertexSize D κ) at restore
    change (vertexWithMachinePriceSums round κ mode D width plan tape).2 ≤
      (vertexWithStreamedSampleRestoration round κ mode D plan tape).2+priceCost.eval y at pricedStep
    simp only [priced,eval_add]
    omega
  have extra : (BinarySolverOuterControls.vertex n κ).extra ≤ (y+2)*y := by
    rw [BinarySolverOuterControls.vertex_extra]
    exact confidence_le dimension confidence
  have rows := rowCount_le D dimension bitWidth fields
  have comparisonBound : machineSampleComparisonBudget n width (BinarySolverOuterControls.vertex n κ).extra
      (vertexWithMachinePriceSums round κ mode D width plan tape).2 ≤ compared.eval y := by
    simp only [compared,machineSampleComparisonBudget_eval,eval_X,eval_add,eval_ofNat,eval_mul]
    exact machineSampleComparisonBudget_mono dimension bitWidth extra pricedPaid
  have coverBound : machineCoverRowsAndComparisonsBudget n width (ChargedPhysicalVertexSolver.rowsCount plan)
      ((BinarySolverOuterControls.vertex n κ).extra+1) (base.eval y) ≤ covered.eval y := by
    simp only [covered,machineCoverRowsAndComparisonsBudget_eval,eval_X,eval_add,eval_ofNat,eval_one,eval_mul]
    exact machineCoverRowsAndComparisonsBudget_mono dimension bitWidth rows (Nat.add_le_add_right extra 1) le_rfl
  have ordered := (vertexWithMachineSampleOrder_refines round κ mode D plan tape positive fields).2
  have rowWork := (vertexWithMachineCoverRows_refines round κ mode D plan tape positive fields accounted framedPaid).2
  have draws := (vertexWithMachineCoverDraws_refines round κ mode D plan tape positive fields).2
  have arithmetic := (vertexWithMachineCoverArithmetic_refines round κ mode D plan tape positive fields).2
  have drawBound := machineDrawsExtra_mono dimension
  have arithmeticBound := machineArithmeticExtra_mono dimension confidence
  change (vertexWithMachineCoverArithmetic round κ mode D plan tape positive fields).2 ≤
    (priced+compared+covered+machineDrawsExtra X+machineArithmeticExtra X X).eval y
  simp only [eval_add,machineDrawsExtra_eval,machineArithmeticExtra_eval,eval_X]
  omega

open AddressedEdgeAmplification
open EncodedEdgeLineInput (Input lineSize)
open PhysicalAmplifiedBinaryEdge (lineWithCost)
open PaidDirectEdgeWire (continueWithPlanWithAddressedFrames continueWithPlanWithMachinePriceSums
  continueWithPlanWithMachineSampleOrder_refines
  continueWithPlanWithMachineCoverRows_refines continueWithPlanWithMachineCoverDraws_refines
  continueWithPlanWithMachineCoverArithmetic continueWithPlanWithMachineCoverArithmetic_refines)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem edge (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ {n width : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) (positive : 1 ≤ width),
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ width ∧ D.costs[u.val][v.val].den.size ≤ width) →
    let line := (lineWithCost D).1
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    ∀ fields : (∀ i, StoredBounded (BinaryFractionalRows.get line.costs i) width),
    (continueWithPlanWithMachineCoverArithmetic round κ D mode line plan tape positive fields).2 ≤
      p.eval (n+D.demands.length+width+κ) := by
  obtain ⟨base,frames⟩ := edgeWithAddressedFrames_polynomial round accounted bounded
  obtain ⟨sampleCost,sampleFrames⟩ := edgeWithAddressedSampleFrames_refines round accounted bounded
  obtain ⟨liveCost,live⟩ := edgeWithLiveSampleStorage_refines round accounted bounded
  obtain ⟨sharedCost,shared⟩ := edgeWithSharedLiveStorage_refines round accounted bounded
  obtain ⟨restoreCost,restored⟩ := edgeWithStreamedSampleRestoration_refines round accounted bounded
  obtain ⟨priceCost,prices⟩ := edgeWithMachinePriceSums_work_le round accounted bounded
  let priced := base+sampleCost+liveCost+sharedCost+sampleReadbackEnvelope+restoreCost+priceCost
  let linePoly : Polynomial ℕ := X*2+X^2
  let compared := machineSampleComparisonBudget linePoly X ((X+2)*X) priced
  let covered := machineCoverRowsAndComparisonsBudget linePoly X (2*X+2*linePoly+3) ((X+2)*X+1) base
  refine ⟨priced+compared+covered+machineDrawsExtra X+machineArithmeticExtra X X,?_⟩
  intro n width κ D mode tape positive pricesFit line plan fields
  let y := n+D.demands.length+width+κ
  have dimension : n ≤ y := by dsimp only [y]; omega
  have bitWidth : width ≤ y := by dsimp only [y]; omega
  have confidence : κ ≤ y := Nat.le_add_left _ _
  have readbackSize : n+κ ≤ y := by dsimp only [y]; omega
  have lineDimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly,eval_add,eval_mul,eval_X,eval_ofNat,lineSize,pow_two]
    gcongr
  have framedPaid (bits : Bits) :
      (continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ base.eval y :=
    frames κ D mode bits positive pricesFit
  have pricedPaid : (edgeWithMachinePriceSums round κ D mode line width plan tape).2 ≤ priced.eval y := by
    have sample := (sampleFrames κ D mode tape positive pricesFit).2
    have stored := (live κ D mode tape positive pricesFit).2
    have sharedStorage := (shared κ D mode tape positive pricesFit).2
    have read := (edgeWithChargedSampleReadback_refines round κ D mode line plan tape).2
    have restore := (restored κ D mode tape positive pricesFit).2
    have pricedStep := prices κ D mode tape positive pricesFit fields
    have total : (edgeWithAddressedFrames round κ D mode line plan tape).2 ≤ base.eval y := framedPaid tape
    have readCap := eval_mono sampleReadbackEnvelope readbackSize
    change (edgeWithAddressedSampleFrames round κ D mode line plan tape).2 ≤
      (edgeWithAddressedFrames round κ D mode line plan tape).2+sampleCost.eval y at sample
    change (edgeWithLiveSampleStorage round κ D mode line plan tape).2 ≤
      (edgeWithAddressedSampleFrames round κ D mode line plan tape).2+liveCost.eval y at stored
    change (edgeWithSharedLiveStorage round κ D mode line plan tape).2 ≤
      (edgeWithLiveSampleStorage round κ D mode line plan tape).2+sharedCost.eval y at sharedStorage
    change (edgeWithStreamedSampleRestoration round κ D mode line plan tape).2 ≤
      (edgeWithChargedSampleReadback round κ D mode line plan tape).2+restoreCost.eval y at restore
    change (edgeWithMachinePriceSums round κ D mode line width plan tape).2 ≤
      (edgeWithStreamedSampleRestoration round κ D mode line plan tape).2+priceCost.eval y at pricedStep
    simp only [priced,eval_add]
    omega
  have extra : (BinarySolverOuterControls.edge n κ).extra ≤ (y+2)*y := by
    rw [BinarySolverOuterControls.edge_extra]
    exact confidence_le dimension confidence
  have rows := rowCount_le line lineDimension bitWidth fields
  have comparisonBound : machineSampleComparisonBudget (lineSize n) width (BinarySolverOuterControls.edge n κ).extra
      (continueWithPlanWithMachinePriceSums round κ D mode line width plan tape).2 ≤ compared.eval y := by
    simp only [compared,machineSampleComparisonBudget_eval,eval_X,eval_add,eval_ofNat,eval_mul]
    exact machineSampleComparisonBudget_mono lineDimension bitWidth extra pricedPaid
  have coverBound : machineCoverRowsAndComparisonsBudget (lineSize n) width (ChargedPhysicalVertexSolver.rowsCount plan)
      ((BinarySolverOuterControls.edge n κ).extra+1) (base.eval y) ≤ covered.eval y := by
    simp only [covered,machineCoverRowsAndComparisonsBudget_eval,eval_X,eval_add,eval_ofNat,eval_one,eval_mul]
    exact machineCoverRowsAndComparisonsBudget_mono lineDimension bitWidth rows (Nat.add_le_add_right extra 1) le_rfl
  have ordered := (continueWithPlanWithMachineSampleOrder_refines round κ D mode line plan tape positive fields).2
  have rowWork := (continueWithPlanWithMachineCoverRows_refines round κ D mode line plan tape positive fields
    (fun selected T input bits _ seen => accounted selected T input bits seen) framedPaid).2
  have draws := (continueWithPlanWithMachineCoverDraws_refines round κ D mode line plan tape positive fields).2
  have arithmetic := (continueWithPlanWithMachineCoverArithmetic_refines round κ D mode line plan tape positive fields).2
  have drawBound := machineDrawsExtra_mono dimension
  have arithmeticBound := machineArithmeticExtra_mono dimension confidence
  have paidPrices : (continueWithPlanWithMachinePriceSums round κ D mode line width plan tape).2 ≤ priced.eval y :=
    pricedPaid
  change (continueWithPlanWithMachineCoverArithmetic round κ D mode line plan tape positive fields).2 ≤
    (priced+compared+covered+machineDrawsExtra X+machineArithmeticExtra X X).eval y
  simp only [eval_add,machineDrawsExtra_eval,machineArithmeticExtra_eval,eval_X]
  omega

end DirectedFlowCutGap.AddressedArithmeticRecordedWork
