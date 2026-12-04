import DirectedFlowCutGap.MeasuredLiteralDefaultSourcePolynomial
import DirectedFlowCutGap.AddressedResidualDefaultReadback
import DirectedFlowCutGap.StoredCorridorBitOutputWire
import DirectedFlowCutGap.ComputedCorridorBitOutput
import DirectedFlowCutGap.CertifiedCorridorBitOutput
import DirectedFlowCutGap.CertifiedPaidCorridorWire
import DirectedFlowCutGap.CertifiedDensePaidExample
import DirectedFlowCutGap.CertifiedVertexHorizonEdgeFamily
import DirectedFlowCutGap.AutomaticCertifiedResidualCluster
import DirectedFlowCutGap.ResidualClusterCertifiedSampler
import DirectedFlowCutGap.CertifiedResidualHopWire
import DirectedFlowCutGap.AddressedResidualCertifiedSampler

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def A : Adjacency 4 :=
  #v[#v[true,true,false,false], #v[false,true,true,false],
     #v[true,true,true,false], #v[true,true,false,true]]

private def raw (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def w : Weights 4 :=
  let z := BinaryRational.zero
  let unit := BinaryRational.one
  let tiny := raw (1/34)
  #v[#v[unit,raw (33/34),z,z], #v[z,unit,tiny,z],
     #v[tiny,tiny,unit,z], #v[tiny,tiny,z,unit]]

private def twoPaths : Adjacency 4 :=
  #v[#v[false,false,true,false], #v[false,false,true,false],
     #v[false,false,false,true], #v[false,false,false,false]]

private def twoWeights : Weights 4 :=
  let z := BinaryRational.zero
  let long := raw (33/34)
  #v[#v[z,z,long,z], #v[z,z,long,z], #v[z,z,z,raw (1/34)], #v[z,z,z,z]]

private def sameStoredWeights (before after : Weights 4) : Bool :=
  (List.finRange 4).all fun s => (List.finRange 4).all fun t =>
    let a : BinaryRational.Fraction := (before.get s).get t
    let b : BinaryRational.Fraction := (after.get s).get t
    a.num == b.num && a.den == b.den

private def checkPackedPreparation (factor : ℕ) (scale : ℚ≥0) (tightFactor : ℕ) : IO Unit := do
  let ((yesTable, yesBudget), yesCost) := RationalDemandLightFamily.rescaleAndBudgetWithWork A w 4 factor (raw scale)
  let ((noTable, noBudget), noCost) :=
    RationalDemandLightFamily.rescaleAndBudgetWithWork twoPaths twoWeights 4 tightFactor (raw (33/34))
  let ((picked, adjusted, budget), recorded) := RationalDemandLightFamily.prepareAutoRescaleWithWork A w 4 factor
  let ((pickedNo, adjustedNo, budgetNo), recordedNo) :=
    RationalDemandLightFamily.prepareAutoRescaleWithWork twoPaths twoWeights 4 tightFactor
  unless (BinaryRational.decode picked).value == scale && (BinaryRational.decode pickedNo).value == (33/34 : ℚ≥0) do
    throw (IO.userError "the packed automatic preparation must choose the same exact divisor")
  unless sameStoredWeights adjusted yesTable && sameStoredWeights adjustedNo noTable &&
      budget == yesBudget && budgetNo == noBudget && yesCost < recorded && noCost < recordedNo do
    throw (IO.userError "the packed automatic preparation must preserve the supplied-divisor outcomes")
  IO.println s!"PASS packed divisor and original budget preparation record {recorded} units on acceptance and {recordedNo} on refusal"

private def checkPackedCutConstruction (factor tightFactor : ℕ)
    (expected : List (Finset (Fin 4 × Fin 4))) : IO Unit := do
  let (accepted, acceptedWork) := RationalDemandLightFamily.tryAutoScaledCutsPacked A w 4 factor
  let (refused, refusedWork) := RationalDemandLightFamily.tryAutoScaledCutsPacked twoPaths twoWeights 4 tightFactor
  let (invalid, invalidWork) := RationalDemandLightFamily.tryAutoScaledCutsPacked A w 4 0
  unless accepted == some expected && expected.all (checkDemandCut A (demands A w)) &&
      refused.isNone && invalid.isNone && invalidWork == 4 do
    throw (IO.userError "the packed constructor must retain the original optional cut result")
  IO.println s!"PASS packed constructor emits {expected.length} valid cuts and records preparation {acceptedWork}/{refusedWork}/{invalidWork}"

private def checkCountedConstructor (factor tightFactor : ℕ)
    (expected : List (Finset (Fin 4 × Fin 4))) : IO Unit := do
  let (accepted, visits, closures, prices) := RationalDemandLightFamily.tryAutoCountedCuts A w 4 factor
  let (refused, refusedVisits, refusedClosures, refusedPrices) :=
    RationalDemandLightFamily.tryAutoCountedCuts twoPaths twoWeights 4 tightFactor
  let (invalid, invalidVisits, invalidClosures, invalidPrices) :=
    RationalDemandLightFamily.tryAutoCountedCuts A w 4 0
  unless accepted == (some expected, (RationalDemandLightFamily.tryAutoScaledCutsPacked A w 4 factor).2) &&
      0 < visits && closures ≤ 2 * visits && prices ≤ visits do
    throw (IO.userError "the counted constructor must preserve accepted cuts and preparation")
  unless refused.1.isNone && refusedVisits == 0 && refusedClosures == 0 && refusedPrices == 0 &&
      invalid == (none, 4) && invalidVisits == 0 && invalidClosures == 0 && invalidPrices == 0 do
    throw (IO.userError "refused preparations must make no counted search calls")
  IO.println s!"PASS counted constructor preserves the cut sequence and records {visits} visits, {closures} closure calls and {prices} price-bound calls"

private def checkStoredPriceConstructor (factor tightFactor : ℕ)
    (expected : List (Finset (Fin 4 × Fin 4))) : IO Unit := do
  let (accepted, priceFee) := RationalDemandLightFamily.tryAutoStoredPriceCuts A w 4 factor
  let (refused, refusedFee) := RationalDemandLightFamily.tryAutoStoredPriceCuts twoPaths twoWeights 4 tightFactor
  let (invalid, invalidFee) := RationalDemandLightFamily.tryAutoStoredPriceCuts A w 4 0
  unless accepted == (some expected, (RationalDemandLightFamily.tryAutoScaledCutsPacked A w 4 factor).2) &&
      0 < priceFee do
    throw (IO.userError "stored prices changed accepted cuts or the earlier preparation charge")
  unless refused.1.isNone && refusedFee == 0 && invalid == (none, 4) && invalidFee == 0 do
    throw (IO.userError "a refused input performed price arithmetic")
  IO.println s!"PASS stored price constructor preserves {expected.length} cuts and the preparation fee, price work {priceFee}"


private def checkStoredOracleConstructor (factor tightFactor : ℕ) : IO Unit := do
  let (accepted, paid) := RationalDemandLightFamily.tryAutoStoredOracleCuts A w 4 factor
  let (refused, refusedPaid) := RationalDemandLightFamily.tryAutoStoredOracleCuts twoPaths twoWeights 4 tightFactor
  let (invalid, invalidPaid) := RationalDemandLightFamily.tryAutoStoredOracleCuts A w 4 0
  let (_, visits, closures, prices) := RationalDemandLightFamily.tryAutoCountedCuts A w 4 factor
  let old := RationalDemandLightFamily.tryAutoStoredPriceCuts A w 4 factor
  unless accepted == old && paid.visits == visits && paid.closureChecks == closures &&
      paid.priceChecks == prices && 0 < paid.priceUnits do
    throw (IO.userError "binary price search changed the stored constructor result or search counters")
  let empty (p : StoredPriceOracleHistory.OracleWork) : Bool :=
    p.priceUnits == 0 && p.visits == 0 && p.closureChecks == 0 && p.priceChecks == 0
  unless refused.1.1.isNone && refused.2 == 0 && empty refusedPaid &&
      invalid == ((none, 4), 0) && empty invalidPaid do
    throw (IO.userError "a refused input reached priced search")
  IO.println s!"PASS binary price search preserves {(accepted.1.1.getD []).length} cuts and {visits}/{closures}/{prices} calls, search price work {paid.priceUnits}"


private def checkPreparedCutDraw (factor tightFactor : ℕ)
    (expected : List (Finset (Fin 4 × Fin 4))) : IO Unit := do
  let width := FairBitWords.width expected.length
  let suffix := [true, false, true, false]
  let tape := List.replicate width false ++ suffix
  let source := MeasuredRescaleWire.encode A w
  let (outcome, parserFee) := StoredPreparedCutDraw.drawOnSource 4 factor 1 source tape
  let some ⟨dimension, result, played⟩ := outcome
    | throw (IO.userError "valid graph frame refused by the parser")
  let some ((some cut, drawFee), (rest, used)) := played
    | throw (IO.userError "zero index should draw the first accepted cut")
  let some list := result.cuts
    | throw (IO.userError "packed preparation refused the accepted fixture")
  unless rest == suffix && used == width && 0 < drawFee && 0 < parserFee do
    throw (IO.userError "literal prepared draw changed source fees, bit consumption or suffix")
  if dimensionEq : dimension = 4 then
    let returnedList : List (Finset (Fin 4 × Fin 4)) := dimensionEq ▸ list
    let returnedCut : Finset (Fin 4 × Fin 4) := dimensionEq ▸ cut
    unless returnedList == expected && expected.head? == some returnedCut &&
        checkDemandCut A (demands A w) returnedCut && result.guardUnits == 177451 &&
        result.priceUpdateUnits == 1119455 && result.search.priceUnits == 109204809 &&
        result.search.visits == 511 && result.search.closureChecks == 657 &&
        result.search.priceChecks == 146 && result.feasibilityUnits == 45170036844 &&
        0 < result.setupUnits do
      throw (IO.userError "literal preparation changed the full ordered result or its previously bound ledgers")
    IO.println s!"PASS literal draw preserves {expected.length} cuts and exact suffix after {used} bits, setup work {result.setupUnits}, parser {parserFee}, draw {drawFee}"
  else throw (IO.userError "parser changed the dimension")
  let refused := RationalDemandLightFamily.tryAutoStoredPreparedCuts twoPaths twoWeights 4 tightFactor
  let invalid := RationalDemandLightFamily.tryAutoStoredPreparedCuts A w 4 0
  let broken := StoredPreparedCutDraw.drawOnSource 4 factor 1 [] tape
  unless refused.cuts.isNone && refused.setupUnits == 0 && refused.feasibilityUnits == 0 &&
      invalid.cuts.isNone && invalid.setupUnits == 0 && invalid.feasibilityUnits == 0 &&
      broken.1.isNone && 0 < broken.2 do
    throw (IO.userError "refused input reached the new preparation stages")
  IO.println "PASS budget and static refusals record zero reached preparation, invalid source stops at parsing"

private def checkMaskedPreparedCutDraw (factor tightFactor : ℕ)
    (expected : List (Finset (Fin 4 × Fin 4))) : IO Unit := do
  let width := FairBitWords.width expected.length
  let suffix := [true, false, true, false]
  let tape := List.replicate width false ++ suffix
  let source := MeasuredRescaleWire.encode A w
  let (selected, parsePaid) := StoredCorridorMaskedDraw.drawOnSource 4 factor 1 source tape
  let some ⟨dimension, result, some ((some cut, drawPaid), (rest, used))⟩ := selected
    | throw (IO.userError "the accepted masked sampler did not return a cut")
  let some ordered := result.cuts
    | throw (IO.userError "the accepted masked sampler did not retain its cut list")
  unless rest == suffix && used == width && used == 7 && parsePaid == 2153 && drawPaid == 88668 do
    throw (IO.userError "the masked sampler changed the literal draw or unread suffix")
  if sameSize : dimension = 4 then
    let returnedList : List (Finset (Fin 4 × Fin 4)) := sameSize ▸ ordered
    let returnedCut : Finset (Fin 4 × Fin 4) := sameSize ▸ cut
    let paid := result.searchWork
    unless returnedList == expected && expected.head? == some returnedCut &&
        checkDemandCut A (demands A w) returnedCut && result.guardUnits == 177451 &&
        paid.visits == 511 && paid.closures == 657 && paid.priceChecks == 146 &&
        result.setupUnits == 59961530 && result.updateUnits == 1127631 && paid.priceUnits == 109302045 &&
        paid.closureUnits == 45170089404 && paid.maskUnits == 1328673 do
      throw (IO.userError "masked preparation changed the ordered family, guard, visits, or work ledgers")
    IO.println s!"PASS all {expected.length} ordered cuts, {paid.visits}/{paid.closures}/{paid.priceChecks} calls, unread suffix after {used} bits"
    IO.println s!"PASS setup/update/price/closure/mask {result.setupUnits}/{result.updateUnits}/{paid.priceUnits}/{paid.closureUnits}/{paid.maskUnits}"
  else throw (IO.userError "parser changed the dimension")
  let noPreparation (result : RationalDemandLightFamily.MaskedPreparedCutResult 4) :=
    let paid := result.searchWork
    result.cuts.isNone && result.setupUnits == 0 && result.updateUnits == 0 &&
      paid.visits == 0 && paid.closures == 0 && paid.priceChecks == 0 &&
      paid.priceUnits == 0 && paid.closureUnits == 0 && paid.maskUnits == 0
  let refused := RationalDemandLightFamily.tryAutoMaskedPreparedCuts twoPaths twoWeights 4 tightFactor
  let invalid := RationalDemandLightFamily.tryAutoMaskedPreparedCuts A w 4 0
  let malformed := StoredCorridorMaskedDraw.drawOnSource 4 factor 1 [] tape
  unless noPreparation refused && noPreparation invalid && malformed.1.isNone && 0 < malformed.2 do
    throw (IO.userError "a rejected input reached preparation or search")
  IO.println "PASS budget and static refusal skip the masked search, malformed input stops at parsing"

private def checkFlaggedDraw (factor tightFactor : ℕ)
    (expected : List (Finset (Fin 4 × Fin 4))) : IO Unit := do
  let suffix := [true, false, true, false]
  let tape := List.replicate (FairBitWords.width expected.length) false ++ suffix
  let source := MeasuredRescaleWire.encode A w
  let (selected, parserFee) := StoredCorridorFlaggedWire.drawOnSourceWithWork 4 factor 1 source tape
  let some ⟨dimension, result⟩ := selected | throw (IO.userError "the graph frame was rejected")
  let some ((some cut, drawFee), (rest, used)) := result.drawn
    | throw (IO.userError "the first mask did not produce a cut")
  if sameSize : dimension = 4 then
    let returned : Finset (Fin 4 × Fin 4) := sameSize ▸ cut
    let work := result.searchWork
    unless expected.length == 73 && expected.head? == some returned &&
        checkDemandCut A (demands A w) returned && used == 7 && rest == suffix &&
        parserFee == 2153 && drawFee == 88668 && result.guardUnits == 177451 &&
        result.setupUnits == 59965940 && result.updateUnits == 1127631 &&
        work.visits == 511 && work.closures == 657 && work.priceChecks == 146 &&
        work.priceUnits == 109302045 && work.closureUnits == 45170089404 && work.maskUnits == 1328673 do
      throw (IO.userError "flagged selection changed the first cut, tape or work ledgers")
    IO.println s!"PASS flagged draw in the 73-cut family preserves the first cut, uses {used} bits and charges {result.setupUnits} setup units"
  else throw (IO.userError "the parser changed the dimension")
  let noSearch (r : RationalDemandLightFamily.FlaggedDrawResult 4) :=
    r.drawn.isNone && r.setupUnits == 0 && r.updateUnits == 0 &&
    r.searchWork.priceUnits == 0 && r.searchWork.closureUnits == 0 && r.searchWork.maskUnits == 0
  let refused := RationalDemandLightFamily.tryAutoFlaggedDrawWithWork twoPaths twoWeights 4 tightFactor 1 tape
  let invalid := RationalDemandLightFamily.tryAutoFlaggedDrawWithWork A w 4 0 1 tape
  unless noSearch refused && noSearch invalid &&
      (StoredCorridorFlaggedWire.drawOnSourceWithWork 4 factor 1 [] tape).1.isNone do
    throw (IO.userError "refusal or malformed input reached flagged preparation")
  IO.println "PASS both flagged guard refusals skip setup and search, malformed frames stop at parsing"

private def checkBitOutput : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let zero := BinaryRational.zero
  let weights : Weights 2 := #v[#v[zero, BinaryRational.one], #v[zero, zero]]
  let suffix := [true, false, true]
  let tape := List.replicate 5 false ++ suffix
  let source := MeasuredRescaleWire.encode graph weights
  let (result, parserFee) := StoredCorridorBitOutputWire.drawOnSource 2 1 1 source tape
  let some ⟨dimension, some drawn⟩ := result
    | throw (IO.userError "the guarded bit-output draw did not produce a result")
  let some ⟨_, depleted⟩ := (StoredCorridorBitOutputWire.drawOnSource 2 1 1 source []).1
    | throw (IO.userError "depletion should be reported after parsing")
  unless dimension == 2 && drawn.bits == some [false, true, false, false] &&
      drawn.remaining == (suffix, 5) && parserFee == 587 &&
      drawn.writeUnits == 201806 && depleted.isNone &&
      (StoredCorridorBitOutputWire.drawOnSource 2 1 1 [] tape).1.isNone do
    throw (IO.userError "the guarded bit output changed the frame, work or tape")
  IO.println s!"PASS original edge frame writes {drawn.bits.getD []}, charges {drawn.writeUnits} output units and preserves the suffix"

private def checkReachedBitSampler : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let zero := BinaryRational.zero
  let weights : Weights 2 := #v[#v[zero, BinaryRational.one], #v[zero, zero]]
  let suffix := [true, false, true]
  let tape := List.replicate 5 false ++ suffix
  let source := MeasuredRescaleWire.encode graph weights
  let (parsed, parserFee) := StoredCorridorBitOutputWire.drawOnSourceWithWork 2 1 1 source tape
  let some ⟨dimension, completed⟩ := parsed
    | throw (IO.userError "the complete input was not parsed")
  let some output := completed.drawn
    | throw (IO.userError "the complete input did not finish the draw")
  let some ⟨_, depleted⟩ := (StoredCorridorBitOutputWire.drawOnSourceWithWork 2 1 1 source []).1
    | throw (IO.userError "the depleted input was not parsed")
  let some ⟨_, refused⟩ := (StoredCorridorBitOutputWire.drawOnSourceWithWork 2 0 1 source tape).1
    | throw (IO.userError "the refused input was not parsed")
  unless dimension == 2 && parserFee == 587 && output.bits == some [false, true, false, false] &&
      output.remaining == (suffix, 5) && output.writeUnits == 201806 &&
      completed.samplerUnits == output.sampleUnits && 0 < completed.familySize &&
      depleted.drawn.isNone && 0 < depleted.samplerUnits && depleted.samplerUnits < completed.samplerUnits &&
      depleted.setupUnits == completed.setupUnits && depleted.updateUnits == completed.updateUnits &&
      depleted.familySize == completed.familySize &&
      depleted.samplerUnits ≤ MeasuredFamilySampler.tapeBudget depleted.familySize 1 0 &&
      refused.drawn.isNone && refused.familySize == 0 && refused.samplerUnits == 0 &&
      (StoredCorridorBitOutputWire.drawOnSourceWithWork 2 1 1 [] tape).1.isNone do
    throw (IO.userError "the measured literal draw lost or changed a reached charge")
  IO.println s!"PASS literal sampler preserves both completed and depleted work, charges {completed.samplerUnits}/{depleted.samplerUnits}"

private def checkComputedCorridorBits : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let zero := BinaryRational.zero
  let weights : Weights 2 := #v[#v[zero, BinaryRational.one], #v[zero, zero]]
  let source := MeasuredRescaleWire.encode graph weights
  let suffix := [true, false, true]
  let (guarded, parserFee) := ComputedCorridorBitOutput.drawOnSource 2 1 source (List.replicate 5 false ++ suffix)
  let some ⟨2, accepted⟩ := guarded | throw (IO.userError "accepted frame did not decode at dimension two")
  let some chosen := accepted.drawn | throw (IO.userError "accepted frame did not finish sampling")
  let (backstop, fallbackFee) := ComputedCorridorBitOutput.drawOnSource 0 1 source (List.replicate 3 false ++ suffix)
  let some ⟨2, fallback⟩ := backstop | throw (IO.userError "fallback frame did not decode at dimension two")
  let some selected := fallback.drawn | throw (IO.userError "fallback did not finish sampling")
  let some ⟨_, depleted⟩ := (ComputedCorridorBitOutput.drawOnSource 2 1 source []).1
    | throw (IO.userError "depleted frame did not decode")
  let expected := some [false, true, false, false]
  unless ComputedCorridorBitOutput.factorFor graph weights == 1 && parserFee == 587 && fallbackFee == parserFee &&
      chosen.bits == expected && selected.bits == expected &&
      chosen.remaining == (suffix, 5) && selected.remaining == (suffix, 3) &&
      fallback.setupUnits == 0 && fallback.familySize == 4 && 0 < accepted.setupUnits &&
      depleted.drawn.isNone && depleted.familySize == accepted.familySize &&
      depleted.setupUnits == accepted.setupUnits && 0 < depleted.samplerUnits &&
      (ComputedCorridorBitOutput.drawOnSource 2 1 [] []).1.isNone do
    throw (IO.userError "computed-factor draw changed the cut, branch, charges, or unread tape")
  IO.println "PASS computed factor one selects the correct guarded and fallback cuts and preserves both suffixes"

private def checkCertifiedCorridorBits : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let zero := BinaryRational.zero
  let weights : Weights 2 := #v[#v[zero, BinaryRational.one], #v[zero, zero]]
  let source := MeasuredRescaleWire.encode graph weights
  let suffix := [true, false, true]
  let (candidate, fee) := CertifiedCorridorBitOutput.tryMasks graph weights 2 128
  let some masks := candidate | throw (IO.userError "the measured candidate did not certify")
  let used := FairBitWords.width masks.length
  let (guarded, parser) := CertifiedCorridorBitOutput.drawOnSource 2 128 1 source (List.replicate used false ++ suffix)
  let some ⟨2, ((some accepted, sampling), certificate)⟩ := guarded
    | throw (IO.userError "the checked source did not finish bit output")
  let (refused, fallbackParser) := CertifiedCorridorBitOutput.drawOnSource 2 0 1 source (List.replicate 3 false ++ suffix)
  let some ⟨2, ((some fallback, fallbackSampling), fallbackCertificate)⟩ := refused
    | throw (IO.userError "the capped source did not finish its fallback output")
  let some ⟨2, ((depleted, reached), partialCertificate)⟩ := (CertifiedCorridorBitOutput.drawOnSource 2 128 1 source []).1
    | throw (IO.userError "the depleted source did not decode")
  let expected := some [false, true, false, false]
  unless masks.length == 21 && 0 < fee && certificate == fee && fallbackCertificate == 0 &&
      parser == 587 && fallbackParser == parser && accepted.bits == expected && fallback.bits == expected &&
      accepted.remaining == (suffix, used) && fallback.remaining == (suffix, 3) &&
      sampling == accepted.sampleUnits && fallbackSampling == fallback.sampleUnits &&
      depleted.isNone && 0 < reached && partialCertificate == certificate &&
      (CertifiedCorridorBitOutput.drawOnSource 2 128 1 [] []).1.isNone do
    throw (IO.userError "the certified wire changed the output, branch, recorded work, or unread tape")
  IO.println s!"PASS certified literal draw checks {masks.length} masks with {fee} units and retains that charge on depletion"


private def checkMeasuredPaidCorridorWire : IO Unit := do
  let adjacency := CertifiedDensePaidExample.adjacency
  let weights := CertifiedDensePaidExample.weights
  let tape := [true, false, true, false, false]
  let source := MeasuredRescaleWire.encode adjacency weights
  let (reference, checkedFee) := CertifiedPaidCorridorMask.tryMask adjacency weights
  let (selected, fee) := CertifiedPaidCorridorMask.tryMaskBinary adjacency weights
  let some mask := selected | throw (IO.userError "metered selection did not find its certified cut")
  let (returned, parser) := CertifiedPaidCorridorWire.drawBinaryOnSource source tape
  let some ⟨4, (some output, charged)⟩ := returned
    | throw (IO.userError "the binary-paid literal shortcut did not write its cut")
  let ((factor, shortcut), classifier) := MeasuredCertifiedPaidFactor.prepare adjacency weights
  unless reference == selected && factor == 2 && shortcut && 0 < classifier &&
      (StoredCorridorCutMask.toCut mask).card == 11 && output.bits == some mask.toList &&
      output.sampleUnits == 0 && output.remaining == (tape, 0) &&
      0 < parser && classifier < fee && fee < checkedFee && charged == fee &&
      (CertifiedPaidCorridorWire.drawBinaryOnSource [] tape).1.isNone do
    throw (IO.userError "metered mass or deterministic bit output changed the certified result")
  IO.println s!"PASS binary-classified dense singleton writes 16 bits without drawing, charges {fee} preparation units including {classifier} for classification"


private def checkVertexHorizon : IO Unit := do
  let dense : Adjacency 33 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s ≠ t)
  let tiny := raw (1/32)
  let weights : Weights 33 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s = t then BinaryRational.zero else if s = 0 then BinaryRational.one else tiny
  let [cut] := CertifiedVertexHorizonEdgeFamily.cuts dense weights |
    throw (IO.userError "expected one cut on the 33-vertex dense input")
  unless cut.card == 1056 && decide ((1, 2) ∈ cut) && decide ((0, 1) ∈ cut) do
    throw (IO.userError "full allowance did not select the one-thirty-second arc and all actual arcs")
  IO.println "PASS dense 33-vertex input uses one original cut with 1056 arcs at the factor-16 allowance"

private def checkAutomaticResidualClusters : IO Unit := do
  let label (v : Fin 41) : Fin 41 := if v.val < 20 then 0 else if v.val < 40 then 1 else 2
  let dense : Adjacency 41 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s ≠ t)
  let tiny := raw (1/32)
  let weights : Weights 41 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s = t then BinaryRational.zero else if label s = label t then tiny else BinaryRational.one
  let [cut] := AutomaticCertifiedResidualCluster.cuts dense weights |
    throw (IO.userError "automatic grouping should produce one original cut")
  unless cut.card == 880 && decide ((0, 20) ∈ cut) && decide ((40, 1) ∈ cut) &&
      decide ((0, 1) ∉ cut) do
    throw (IO.userError "automatic cut should contain just the two-way crossing arcs")
  unless CertifiedResidualClusterGuard.tryCutFlags dense weights label == some cut do
    throw (IO.userError "automatic grouping should match the supplied block certificate")
  IO.println "PASS automatic labels recover the two dense blocks and singleton, selecting exactly 880 original arcs"

private def checkMeteredResidualWire : IO Unit := do
  let block (v : Fin 6) := decide (v.val < 3)
  let adjacency : Adjacency 6 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s ≠ t)
  let weights : Weights 6 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s = t then BinaryRational.zero else if block s = block t then raw (1/32) else BinaryRational.one
  let longPath : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1 = t.val)
  let longWeights : Weights 18 := Vector.ofFn fun _ => Vector.replicate 18 (raw (3/50))
  let tape := [true,false,true]
  let source := MeasuredRescaleWire.encode adjacency weights
  let (returned, parser) := MeasuredResidualClusterWire.drawSource source tape
  let some ⟨6, (some output, completed)⟩ := returned |
    throw (IO.userError "closed two-block input should write its cut")
  let expected := (List.finRange (6*6)).map fun j =>
    let e := (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin (6*6)).symm j
    block e.1 != block e.2
  unless output.bits == some expected && expected.length == 36 && expected.countP id == 18 &&
      output.sampleUnits == 0 && output.remaining == (tape, 0) &&
      0 < parser && 0 < completed && 0 < output.writeUnits do
    throw (IO.userError "literal output, work or suffix changed")
  IO.println s!"PASS residual certificate writes 36 bits with 18 crossing arcs, keeps tape, parser/setup/writer {parser}/{completed}/{output.writeUnits}"
  let refusalSource := MeasuredRescaleWire.encode longPath longWeights
  let (refusal, refusalParse) := MeasuredResidualClusterWire.drawSource refusalSource tape
  let some ⟨18, (none, checked)⟩ := refusal |
    throw (IO.userError "long thin residual block should be refused")
  unless 0 < refusalParse && 0 < checked && (MeasuredResidualClusterWire.drawSource [] tape).1.isNone do
    throw (IO.userError "the refusal or parser-only path changed")
  IO.println s!"PASS long residual refusal records {checked} modeled units before output, malformed input stops at parsing"

private def checkResidualClusterSampler : IO Unit := do
  let block (v : Fin 6) := decide (v.val < 3)
  let adjacency : Adjacency 6 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s ≠ t)
  let weights : Weights 6 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s = t then BinaryRational.zero else if block s = block t then raw (1/32) else BinaryRational.one
  let fallbackAdjacency : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let fallbackWeights : Weights 2 := #v[#v[BinaryRational.zero,raw (1/2)],
    #v[BinaryRational.zero,BinaryRational.zero]]
  let tape := [true,false,true]
  let source := MeasuredRescaleWire.encode adjacency weights
  let (found, parser) := ResidualClusterCertifiedSampler.drawSource 0 0 0 source tape
  let some ⟨6, accepted⟩ := found | throw (IO.userError "the accepted source shape changed")
  let some out := accepted.output | throw (IO.userError "zero-trial paid branch should still emit its cut")
  let expected := (List.finRange (6*6)).map fun j =>
    let e := (finProdFinEquiv : Fin 6 × Fin 6 ≃ Fin (6*6)).symm j
    block e.1 != block e.2
  unless out.bits == some expected && out.remaining == (tape,0) && 0 < parser &&
      0 < accepted.residualWork && accepted.samplerWork == 0 && accepted.certificateWork == 0 do
    throw (IO.userError "the accepted branch performed or lost fallback work")
  IO.println "PASS accepted literal paid branch emits 36 bits with zero trials, no fallback work and exact tape"
  let fallbackSource := MeasuredRescaleWire.encode fallbackAdjacency fallbackWeights
  let fair := List.replicate 24 false
  let (fallback, fallbackParser) := ResidualClusterCertifiedSampler.drawSource 0 0 1 fallbackSource fair
  let some ⟨2, selected⟩ := fallback | throw (IO.userError "the fallback source shape changed")
  let some out := selected.output | throw (IO.userError "the subunit fallback did not complete")
  let general := CertifiedCorridorBitOutput.drawOnGraph fallbackAdjacency fallbackWeights 0 0 1 fair
  unless out.bits == some (List.replicate 4 false) && 0 < fallbackParser && 0 < selected.residualWork &&
      selected.output.map StoredCorridorMaskBitDraw.Output.remaining ==
        general.1.1.map StoredCorridorMaskBitDraw.Output.remaining &&
      selected.samplerWork == general.1.2 && selected.certificateWork == general.2 &&
      (ResidualClusterCertifiedSampler.drawSource 0 0 1 [] fair).1.isNone do
    throw (IO.userError "the fallback lost its original output, suffix or fees")
  IO.println "PASS structural refusal retains the exact original fallback bits, suffix and fees"

private def hopDense : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s ≠ t)

private def hopPaidWeight : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1/16 : ℚ≥0))).1

private def hopConnectedBlocks : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if (s.val < 9 ↔ t.val < 9) ∨ (s = 0 ∧ t = 9) then BinaryRational.zero else hopPaidWeight

private def hopDirectedChain : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
  decide (s.val + 1 = t.val)

private def hopCycle : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
  decide (s.val + 1 = t.val ∨ (s = 17 ∧ t = 0))

private def hopClosingWeight : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if s = 17 ∧ t = 0 then (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat 2)).1
  else BinaryRational.zero

private def checkCertifiedResidualHop : IO Unit := do
  let selected := CertifiedResidualHopGuard.tryCut hopDense hopConnectedBlocks
  unless selected.map Finset.card == some 161 &&
      (AutomaticCertifiedResidualCluster.tryCut hopDense hopConnectedBlocks).isNone do
    throw (IO.userError "Expected exactly 161 paid arcs and refusal by the weak-cluster guard")
  IO.println "PASS one-way residual bridge leaves two dense blocks and selects exactly 161 paid original arcs"
  unless CertifiedResidualHopGuard.check (graph hopDirectedChain) 17 &&
      !CertifiedResidualHopGuard.check (graph hopDirectedChain) 16 &&
      (CertifiedResidualHopGuard.tryCut hopCycle hopClosingWeight).isNone do
    throw (IO.userError "Expected the residual path of exactly 17 hops to distinguish the cutoffs")
  IO.println "PASS reachable 17-hop path meets its exact cutoff and refuses the paid singleton at 16 hops"
  let metered := CertifiedResidualHopGuard.tryMaskWithWork hopDense hopConnectedBlocks
  let refused := CertifiedResidualHopGuard.tryMaskWithWork hopCycle hopClosingWeight
  unless metered.1.map MeasuredCommonArcs.maskSupport == selected &&
      decide (metered.2 ≤ CertifiedResidualHopGuard.budget 18 16) &&
      refused.1.isNone && decide (0 < refused.2 ∧ refused.2 ≤ CertifiedResidualHopGuard.budget 18 16) do
    throw (IO.userError "Recorded hop guard produced a different mask or exceeded its bound")
  IO.println s!"PASS binary paid flags match the cut, with {metered.2}/{refused.2} recorded acceptance/refusal units"
  let tape := [true, false, true, true, false]
  let encoded := MeasuredRescaleWire.encode hopDense hopConnectedBlocks
  let attempt := CertifiedResidualHopWire.drawSource encoded tape
  match attempt.1 with
  | some ⟨n, (some output, preparation)⟩ =>
    unless n == 18 && output.bits.map List.length == some 324 &&
        output.bits.map (List.countP id) == some 161 && output.remaining == (tape, 0) &&
        output.sampleUnits == 0 do
      throw (IO.userError "Expected original-order literal output and the complete tape suffix")
    IO.println s!"PASS literal hop guard wrote 324 bits with 161 paid arcs and kept the whole tape, parser/setup/writer {attempt.2}/{preparation}/{output.writeUnits}"
  | _ => throw (IO.userError "Expected acceptance of the encoded one-way residual bridge")
  let refused := CertifiedResidualHopWire.drawSource (MeasuredRescaleWire.encode hopCycle hopClosingWeight) tape
  match refused.1 with
  | some ⟨n, (none, preparation)⟩ =>
    unless n == 18 && decide (0 < preparation) && (CertifiedResidualHopWire.drawSource [] tape).1.isNone do
      throw (IO.userError "Expected the reached refusal fee and parser-only malformed output")
    IO.println s!"PASS literal hop refusal preserves {preparation} reached units and malformed input stops at parsing"
  | _ => throw (IO.userError "Expected graph refusal rather than output on the encoded 17-hop residual")

private def hopDemandPaid (s t : Fin 18) : Bool :=
  decide ((s.val < 9 ∧ 9 ≤ t.val ∨ t.val < 9 ∧ 9 ≤ s.val) ∧ ¬(s = 0 ∧ t = 9))

private def hopDemandLengths : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if t.val < 9 ∧ 9 ≤ s.val then BinaryRational.one
  else if hopDemandPaid s t then hopPaidWeight
  else BinaryRational.zero

private def checkCertifiedResidualHopDemand : IO Unit := do
  let demand : Fin 18 × Fin 18 := (9, 0)
  unless RationalEdgeThresholds.far hopDense hopDemandLengths demand do
    throw (IO.userError "Expected an actual threshold demand in the original graph")
  let some cut := CertifiedResidualHopGuard.tryCut hopDense hopDemandLengths |
    throw (IO.userError "Expected the residual hop guard to accept the dense bridge")
  unless RationalExactEdgeOracle.checkDemandCut hopDense [demand] cut do
    throw (IO.userError "Expected the paid cut to separate the original threshold demand")
  let frame := MeasuredRescaleWire.encode hopDense hopDemandLengths
  let tape := [true, false, true, true, false]
  let some ⟨n, (some output, preparation)⟩ := (CertifiedResidualHopWire.drawSource frame tape).1 |
    throw (IO.userError "Expected the literal paid cut on the original graph")
  let expected := (List.finRange 18).flatMap fun s => (List.finRange 18).map (hopDemandPaid s)
  unless n == 18 && cut.card == 161 && output.bits == some expected &&
      output.remaining == (tape, 0) && output.sampleUnits == 0 do
    throw (IO.userError "Literal original-order mask or unread tape disagrees")
  IO.println s!"PASS real reverse threshold demand is separated, all 324 original-order bits match and tape stays unread, {preparation} preparation units"

private def addressedSamplerDense : Adjacency 4 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s ≠ t)
private def addressedSamplerHigh : Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if s = t ∨ (s = 0 ∧ t = 1) then BinaryRational.zero else BinaryRational.one
private def addressedSamplerLow : Weights 4 := Vector.replicate 4 (Vector.replicate 4 BinaryRational.zero)

private def checkAddressedResidualSampler : IO Unit := do
  let accepted := AddressedPaidResidualHop.prepare addressedSamplerDense addressedSamplerHigh
  let rejected := AddressedPaidResidualHop.prepare addressedSamplerDense addressedSamplerLow
  unless accepted.1 == (CertifiedResidualHopGuard.tryMaskWithWork addressedSamplerDense addressedSamplerHigh).1 &&
      accepted.1.map (Finset.card ∘ MeasuredCommonArcs.maskSupport) == some 11 && rejected.1.isNone do
    throw (IO.userError "Addressed paid masks disagree with the certified guard")
  unless decide (accepted.2 ≤ AddressedPaidResidualHop.budget 4 4 16 ∧
      rejected.2 ≤ AddressedPaidResidualHop.budget 4 4 0) do
    throw (IO.userError "Addressed paid preparation exceeded its recorded bounds")
  IO.println s!"PASS addressed paid preparation matches all flags with 11 paid arcs, recorded {accepted.2}/{rejected.2}"
  unless rejected.2 == (MeasuredCertifiedPaidFactor.prepare addressedSamplerDense addressedSamplerLow).2 + 4 do
    throw (IO.userError "Zero-factor preparation reached the paid scan or addressed distances")
  IO.println "PASS zero factor stops after classification and skips both follow-on stages"
  let tape := [true, false, true, true, false]
  let input := MeasuredRescaleWire.encode addressedSamplerDense addressedSamplerHigh
  let addressed := AddressedResidualHopWire.drawSource input tape
  let original := CertifiedResidualHopWire.drawSource input tape
  let some ⟨n, (some output, preparation)⟩ := addressed.1 |
    throw (IO.userError "Expected addressed literal acceptance")
  let some ⟨m, (some reference, _)⟩ := original.1 |
    throw (IO.userError "Expected baseline literal acceptance")
  unless n == 4 && m == n && output.bits == reference.bits && output.bits.map List.length == some 16 &&
      output.bits.map (List.countP id) == some 11 && output.remaining == (tape, 0) &&
      output.sampleUnits == 0 && output.writeUnits == reference.writeUnits do
    throw (IO.userError "Addressed output, writer or unread tape differs from the exact baseline")
  let refused := AddressedResidualHopWire.drawSource (MeasuredRescaleWire.encode addressedSamplerDense addressedSamplerLow) tape
  let some ⟨_, (none, refusedPreparation)⟩ := refused.1 |
    throw (IO.userError "Expected addressed literal refusal with the reached fee")
  unless refusedPreparation == rejected.2 && (AddressedResidualHopWire.drawSource [] tape).1.isNone do
    throw (IO.userError "Refusal or malformed parsing ran the literal writer")
  IO.println s!"PASS addressed literal emits the same 16-bit mask and exact unread tape, recorded {addressed.2}/{preparation}/{output.writeUnits}"
  IO.println s!"PASS addressed literal refusal keeps {refusedPreparation} reached units and malformed source stops at parsing"
  let some ⟨_, (direct, firstFee)⟩ := (AddressedResidualCertifiedSampler.drawSource 0 0 0 input tape).1 |
    throw (IO.userError "Expected deterministic addressed sampling at zero trials")
  let some directOutput := direct.output |
    throw (IO.userError "Expected addressed singleton output")
  unless directOutput.bits == some (List.ofFn fun i : Fin 16 =>
        let e := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm i
        decide (e.1 ≠ e.2 ∧ e ≠ (0,1))) && directOutput.remaining == (tape, 0) &&
      direct.residualWork == 0 && direct.samplerWork == 0 && direct.certificateWork == 0 &&
      firstFee == preparation do
    throw (IO.userError "The addressed sampler executed downstream work on its shortcut")
  IO.println "PASS addressed sampler emits exact singleton bits at zero trials with no downstream work and all tape unread"
  let lowInput := MeasuredRescaleWire.encode addressedSamplerDense addressedSamplerLow
  let some ⟨_, (fallback, reached)⟩ := (AddressedResidualCertifiedSampler.drawSource 0 0 1 lowInput tape).1 |
    throw (IO.userError "Expected addressed refusal to use the original weighted fallback")
  let some ⟨_, expected⟩ := (ResidualClusterCertifiedSampler.drawSource 0 0 1 lowInput tape).1 |
    throw (IO.userError "Expected a parsed original fallback")
  let some fallbackOutput := fallback.output |
    throw (IO.userError "Expected original fallback output")
  let some expectedOutput := expected.output |
    throw (IO.userError "Expected baseline output")
  unless fallbackOutput.bits == expectedOutput.bits && fallbackOutput.remaining == expectedOutput.remaining &&
      fallbackOutput.writeUnits == expectedOutput.writeUnits && fallback.residualWork == expected.residualWork &&
      fallback.samplerWork == expected.samplerWork && fallback.certificateWork == expected.certificateWork &&
      reached == rejected.2 && (AddressedResidualCertifiedSampler.drawSource 0 0 0 [] tape).1.isNone do
    throw (IO.userError "Addressed refusal altered the original fallback or malformed handling")
  IO.println "PASS addressed sampler refusal preserves original fallback bits, suffix and fees with parser-only malformed input"

private def defaultTapeChain (n : ℕ) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def defaultTapeUnitLengths : Weights 10 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if s.val + 1 = t.val then raw (1/9) else BinaryRational.zero

private def checkTotalDefaultTape : IO Unit := do
  let suffix : BinaryArithmetic.Bits := [true,false,true,false]
  let single : Weights 2 := #v[#v[BinaryRational.zero,BinaryRational.one], #v[BinaryRational.zero,BinaryRational.zero]]
  let shortcut := MeasuredRescaleWire.encode (defaultTapeChain 2) single
  let some ⟨2,some immediate⟩ := AddressedResidualDefaultSampler.drawBits shortcut suffix |
    throw (IO.userError "the singleton shortcut returned no literal mask")
  unless immediate.bits == [false,true,false,false] && !immediate.defaulted &&
      immediate.remaining == (suffix,0) do
    throw (IO.userError "the singleton shortcut changed the mask or consumed tape")
  IO.println "PASS singleton emits all four original-order bits and leaves the entire tape unread"
  let A := defaultTapeChain 10
  let source := MeasuredRescaleWire.encode A defaultTapeUnitLengths
  let count := AddressedResidualDefaultSampler.sampleBits A defaultTapeUnitLengths
  let rejects := List.replicate count true ++ suffix
  let observed := AddressedResidualDefaultSampler.drawBits source rejects
  let some ⟨10,some fallback⟩ := observed |
    throw (IO.userError "the refused shortcut returned no valid default")
  let some cut := AddressedResidualDefaultReadback.decode 10 observed |
    throw (IO.userError "the fallback mask could not be read")
  unless count == 25 && fallback.defaulted && fallback.remaining == (suffix,count) &&
      fallback.bits.length == 100 && decide (cut = {(0,1)}) &&
      checkDemandCut A (RationalEdgeThresholds.demands A defaultTapeUnitLengths) cut do
    throw (IO.userError "trial exhaustion changed the first valid cut, mask, or unread suffix")
  IO.println "PASS long residual path refuses the shortcut, all 25 bits reject and the first valid original cut is serialized"
  let some ⟨10,some early⟩ := AddressedResidualDefaultSampler.drawBits source (List.replicate 5 false ++ suffix) |
    throw (IO.userError "the first admissible word returned no mask")
  unless early.bits == fallback.bits && !early.defaulted && early.remaining == (suffix,5) do
    throw (IO.userError "the first admissible word changed the original mask or suffix")
  let some ⟨10,none⟩ := AddressedResidualDefaultSampler.drawBits source (List.replicate 24 true) |
    throw (IO.userError "the exhausted tape was treated as a completed default")
  unless (AddressedResidualDefaultSampler.drawBits [] suffix).isNone do
    throw (IO.userError "malformed source was accepted")
  IO.println "PASS first admissible word leaves the suffix, depleted tape and malformed input produce no mask"

private def originalDemandPaidCycle : Adjacency 18 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val ∨ (s.val = 17 ∧ t.val = 0))

private def originalDemandPaidCycleLengths : Weights 18 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val + 1 = t.val then raw (1/64) else if s.val = 17 ∧ t.val = 0 then BinaryRational.one else BinaryRational.zero

private def checkOriginalDemandSingleton : IO Unit := do
  unless (AddressedPaidResidualHop.prepare originalDemandPaidCycle originalDemandPaidCycleLengths).1.isNone do
    throw (IO.userError "the 17-hop residual chain should exceed the structural cutoff")
  let some selected := OriginalDemandPaidSingleton.selectCertified originalDemandPaidCycle originalDemandPaidCycleLengths |
    throw (IO.userError "the actual-demand check refused a feasible singleton")
  let thresholdPairs := demands originalDemandPaidCycle originalDemandPaidCycleLengths
  unless thresholdPairs.contains (17,0) && decide (selected = {(17,0)}) &&
      checkDemandCut originalDemandPaidCycle thresholdPairs selected do
    throw (IO.userError "the paid arc failed to separate an original demand")
  IO.println "PASS the 17-hop residual chain exceeds the hop cutoff and the paid reverse arc still cuts every original demand"
  let source := MeasuredRescaleWire.encode originalDemandPaidCycle originalDemandPaidCycleLengths
  let tape := [true,false,true]
  let observed := AddressedResidualDefaultSampler.drawBits source tape
  let some ⟨18,some serialized⟩ := observed |
    throw (IO.userError "the actual-demand singleton did not reach the literal sampler")
  let expected := (List.range (18*18)).map fun i => decide (i = 17*18)
  unless serialized.bits == expected && serialized.remaining == (tape,0) && !serialized.defaulted &&
      AddressedResidualDefaultReadback.decode 18 observed == some selected do
    throw (IO.userError "the actual-demand singleton changed bits or consumed random tape")
  IO.println "PASS the actual-demand singleton reaches the default-capable wire with all 324 exact bits and no tape reads"
  unless (demands (defaultTapeChain 10) defaultTapeUnitLengths).contains (0,9) &&
      (OriginalDemandPaidSingleton.select (defaultTapeChain 10) defaultTapeUnitLengths 1).isNone do
    throw (IO.userError "the exact check accepted an unaffordable cut on the unit chain")
  IO.println "PASS the unit chain has an original demand and no affordable singleton at factor one"

private def measuredDefaultChain (n : ℕ) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def checkMeasuredLiteralDefault : IO Unit := do
  let pending := [true,false,true,false]
  let directWeights : Weights 2 := #v[#v[BinaryRational.zero,BinaryRational.one], #v[BinaryRational.zero,BinaryRational.zero]]
  let directSource := MeasuredRescaleWire.encode (measuredDefaultChain 2) directWeights
  let direct := MeasuredLiteralDefaultSampler.drawSource directSource pending
  let some ⟨2,checked⟩ := direct.1 |
    throw (IO.userError "the unit-arc input did not parse")
  let some frame := checked.frame |
    throw (IO.userError "the unit-arc shortcut did not return a cut")
  unless frame.bits == [false,true,false,false] && frame.remaining == (pending,0) && checked.sampleWork == 0 do
    throw (IO.userError "the measured shortcut changed the literal result or used tape")
  IO.println s!"PASS recorded literal shortcut takes no tape, parser/setup/mask/write {direct.2}/{checked.setupWork}/{checked.maskWork}/{frame.writerWork}"
  let unit : Weights 10 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val + 1 = t.val then raw (1/9) else BinaryRational.zero
  let source := MeasuredRescaleWire.encode (measuredDefaultChain 10) unit
  let fuel := AddressedResidualDefaultTapeBudget.tapeBudget source.length
  let tape := List.replicate fuel true ++ pending
  let exhausted := MeasuredLiteralDefaultSampler.drawSource source tape
  let some ⟨10,reached⟩ := exhausted.1 |
    throw (IO.userError "the unit-chain source did not parse")
  let some out := reached.frame |
    throw (IO.userError "the default did not produce a valid literal mask")
  let decoded := exhausted.1.map (fun ⟨n,result⟩ => ⟨n,result.frame⟩)
  unless out.defaulted && out.remaining == (tape.drop 25,25) &&
      AddressedResidualDefaultReadback.decode 10 decoded == some {(0,1)} &&
      decide (0 < reached.sampleWork ∧ 0 < reached.maskWork) do
    throw (IO.userError "the recorded default changed the selected original cut, tape, or work")
  IO.println s!"PASS recorded default reads 25 bits and emits the exact first cut, parser/setup/sample/mask/write {exhausted.2}/{reached.setupWork}/{reached.sampleWork}/{reached.maskWork}/{out.writerWork}"
  let depleted := MeasuredLiteralDefaultSampler.drawSource source (List.replicate 24 true)
  let some ⟨10,stopped⟩ := depleted.1 |
    throw (IO.userError "the unit-chain source did not parse on a depleted tape")
  let invalid := MeasuredLiteralDefaultSampler.drawSource [] pending
  unless stopped.frame.isNone && stopped.maskWork == 0 && decide (0 < stopped.sampleWork) &&
      invalid.1.isNone && MeasuredLiteralDefaultSampler.recordedTotal invalid == invalid.2 do
    throw (IO.userError "the measured wrapper lost the reached depletion cost or ran after malformed input")
  IO.println s!"PASS depleted default keeps the reached sampler fee {stopped.sampleWork}, malformed input stops at parsing"

def main : IO Unit := do
  let factor := RationalUniversalEdgeFactor.compute 4 (RationalEdgeDecomposition.originalTotal A w)
  unless factor == 2 && decide ((1/4 : ℚ≥0) < RationalOriginalEdgeFamily.lightMass A w factor 4) do
    throw (IO.userError "expected factor two and large light mass")
  if (RationalDemandLightFamily.tryDirectCuts A w 4 factor).isSome then
    throw (IO.userError "the conservative rescaling should lose a threshold demand")
  IO.println "PASS the conservative rescaling loses an original demand"
  let some cuts := RationalDemandLightFamily.tryScaledCuts A w 4 factor (3/4) |
    throw (IO.userError "the checked capped rescaling should preserve the demands within budget")
  unless 0 < cuts.length && cuts.all (checkDemandCut A (demands A w)) do
    throw (IO.userError "every returned cut must meet the original demands")
  IO.println s!"PASS capped rescaling emits {cuts.length} valid original cuts"
  if (RationalDemandLightFamily.tryScaledCuts A w 4 factor (1/4)).isSome then
    throw (IO.userError "the divisor must be at least one half")
  IO.println "PASS the divisor range is checked"
  let scale := RationalDemandLightFamily.maximalScale A w 4 factor
  unless scale == (33/34 : ℚ≥0) do
    throw (IO.userError "expected the tight divisor 33/34")
  let some automatic := RationalDemandLightFamily.tryAutoScaledCuts A w 4 factor |
    throw (IO.userError "expected automatic rescaling to succeed")
  unless automatic == cuts do
    throw (IO.userError "automatic and manual capped rescaling should agree on this graph")
  IO.println s!"PASS the automatic divisor is 33/34 and emits {automatic.length} valid original cuts"
  let tightFactor := RationalUniversalEdgeFactor.compute 4 (RationalEdgeDecomposition.originalTotal twoPaths twoWeights)
  unless tightFactor == 2 &&
      RationalDemandLightFamily.maximalScale twoPaths twoWeights 4 tightFactor == (33/34 : ℚ≥0) do
    throw (IO.userError "expected exact factor two and tight distance 33/34")
  if (RationalDemandLightFamily.tryAutoScaledCuts twoPaths twoWeights 4 tightFactor).isSome then
    throw (IO.userError "the discarded weight cannot pay for both retained arcs")
  IO.println "PASS the tight divisor exceeds the original budget on the shared-light-arc graph"
  let tables := RationalClippedThresholdDistance.rows A w
  unless RationalClippedThresholdDistance.read tables 0 1 == (33/34 : ℚ≥0) &&
      RationalClippedThresholdDistance.read tables 0 0 == 0 &&
      RationalClippedThresholdDistance.read tables 0 3 == 1 do
    throw (IO.userError "cached table must preserve subunit, diagonal, and unreachable distances")
  IO.println "PASS shared target rows preserve subunit, diagonal, and unreachable distances"
  let (measuredScale, distanceWork) := RationalDemandLightFamily.cachedMaximalScaleWithWork A w 4 factor
  unless measuredScale == scale && 0 < distanceWork do
    throw (IO.userError "distance preparation must keep the exact divisor and record its work")
  IO.println s!"PASS reused binary distance tables record {distanceWork} units for the two preparations"
  let (binaryScale, binaryWork) := RationalDemandLightFamily.binaryMaximalScaleWithWork A w 4 factor
  unless binaryScale == scale && distanceWork ≤ binaryWork do
    throw (IO.userError "binary threshold and divisor selection must keep the exact result")
  IO.println s!"PASS binary table and divisor preparation records {binaryWork} units and preserves the divisor"
  let cutoff := raw (1/32)
  let (withRetention, measuredWork) := RationalDemandLightFamily.binaryMaximalScaleWithRetentionWork A w cutoff
  unless withRetention == scale && binaryWork < measuredWork do
    throw (IO.userError "retained table encoding must preserve the exact divisor and add work")
  IO.println s!"PASS the supplied cutoff preserves the divisor and records {measuredWork} units with retained encoding"
  let word := RationalDemandLightFamily.binaryLightCutoffWithWork 4 factor
  let zeroWord := RationalDemandLightFamily.binaryLightCutoffWithWork 4 0
  unless (BinaryRational.decode word.1).value == (1/32 : ℚ≥0) &&
      (BinaryRational.decode zeroWord.1).value == 0 do
    throw (IO.userError "the binary cutoff must agree on positive and zero factors")
  let (computedScale, totalWork) := RationalDemandLightFamily.binaryCompleteDivisorWithWork A w 4 factor
  unless computedScale == scale && measuredWork + word.2 == totalWork do
    throw (IO.userError "the computed cutoff must preserve the divisor and add its recorded work")
  IO.println s!"PASS computed binary cutoff and divisor preparation record {totalWork} units"
  let divisor := raw (33/34)
  let success := RationalDemandLightFamily.rescaleAndBudgetWithWork A w 4 factor divisor
  unless success.1.2 && RationalEdgeDecomposition.originalTotal A success.1.1 == 5 do
    throw (IO.userError "binary rescaling and budget comparison should accept total five")
  let refusal := RationalDemandLightFamily.rescaleAndBudgetWithWork twoPaths twoWeights 4 tightFactor divisor
  unless !refusal.1.2 && RationalEdgeDecomposition.originalTotal twoPaths refusal.1.1 == 2 do
    throw (IO.userError "binary rescaling and budget comparison should refuse total two")
  IO.println s!"PASS binary rescaling and budget check record {success.2} units on acceptance and {refusal.2} on refusal"
  checkPackedPreparation factor scale tightFactor
  checkPackedCutConstruction factor tightFactor automatic
  checkCountedConstructor factor tightFactor automatic
  checkStoredPriceConstructor factor tightFactor automatic
  checkStoredOracleConstructor factor tightFactor
  checkPreparedCutDraw factor tightFactor automatic
  checkMaskedPreparedCutDraw factor tightFactor automatic
  checkFlaggedDraw factor tightFactor automatic
  checkBitOutput
  checkReachedBitSampler
  checkComputedCorridorBits
  checkCertifiedCorridorBits
  checkMeasuredPaidCorridorWire
  checkVertexHorizon
  checkAutomaticResidualClusters
  checkMeteredResidualWire
  checkResidualClusterSampler
  checkCertifiedResidualHop
  checkCertifiedResidualHopDemand
  checkAddressedResidualSampler
  checkTotalDefaultTape
  checkOriginalDemandSingleton
  checkMeasuredLiteralDefault
