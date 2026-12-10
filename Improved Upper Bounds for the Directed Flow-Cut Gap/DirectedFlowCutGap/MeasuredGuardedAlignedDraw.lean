import DirectedFlowCutGap.MeasuredGuardedAlignedDispatch
import DirectedFlowCutGap.GuardedAlignedDefaultDraw
import DirectedFlowCutGap.MeasuredLiteralDefaultSampler
import DirectedFlowCutGap.RationalEliminationFamilyDispatch

/-! Join the measured short-family guards to the literal default sampler. The
recorded-work bound leaves general fallback family construction separate. -/
namespace DirectedFlowCutGap.MeasuredGuardedAlignedDraw

open BinaryArithmetic (Bits value)
open BinaryRational (StoredBounded)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open AddressedResidualDefaultSampler (BitFrame)
open MeasuredLiteralDefaultSampler (Run recordedTotal sampleBudget)

private def writeFrame {n : Nat} (mask : Mask n) (defaulted : Bool)
    (remaining : EncodedSolverBits.Tape) : Option BitFrame :=
  (MeasuredCorridorMaskOutput.write mask).map fun (bits,fee) => ⟨bits,defaulted,fee,remaining⟩

private theorem writeFrame_paid {n : Nat} (mask : Mask n) (defaulted : Bool)
    (remaining : EncodedSolverBits.Tape) :
    ((writeFrame mask defaulted remaining).map BitFrame.writerWork).getD 0 ≤
      MeasuredCorridorMaskOutput.budget n := by
  obtain ⟨fee,bound,wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  simpa only [writeFrame,wrote,Option.map_some,Option.getD_some] using bound

private def drawFamily {n : Nat} (cuts : List (Finset (Edge n))) (work : Nat) (tape : Bits) : Run :=
  if positive : 0 < cuts.length then
    let sampled := MeasuredDefaultFamilySampler.draw cuts positive tape
    match sampled.1 with
    | none => ⟨none,work,sampled.2,0⟩
    | some ((cut,defaulted),remaining) =>
      let mask := MeasuredLiteralCutMask.encode cut
      ⟨writeFrame mask.1 defaulted remaining,work,sampled.2,mask.2⟩
  else ⟨none,work,0,0⟩

private theorem drawFamily_value {n : Nat} (cuts : List (Finset (Edge n))) (work : Nat) (tape : Bits)
    (positive : 0 < cuts.length) :
    (drawFamily cuts work tape).frame = (DefaultFamilySampler.draw cuts positive tape).bind
      (fun ((cut,defaulted),remaining) => writeFrame (StoredCorridorMaskBitDraw.encodeCut cut) defaulted remaining) := by
  unfold drawFamily
  rw [dite_eq_left positive]
  dsimp only
  rw [MeasuredDefaultFamilySampler.draw_eq]
  cases reached : DefaultFamilySampler.draw cuts positive tape with
  | none => rfl
  | some result =>
    obtain ⟨⟨cut,defaulted⟩,remaining⟩ := result
    simp only [Option.bind_some,MeasuredLiteralCutMask.encode_value]

private def complete {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (short : Option (List (Finset (Edge n)))) : List (Finset (Edge n)) :=
  match short with
  | none => RationalOriginalEdgeSampler.cuts data.adjacency w
  | some cuts => cuts

def draw {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n) (tape : Bits) : Run :=
  let selected := MeasuredGuardedAlignedDispatch.select data w
  drawFamily (complete data w selected.1) selected.2 tape

private theorem complete_value {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (period : value data.periodBits = RationalComputedPotential.period w)
    (entries : data.entries = (MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    complete data w (MeasuredGuardedAlignedDispatch.select data w).1 =
      GuardedAlignedEdgeFamily.cuts data.adjacency w := by
  rw [MeasuredGuardedAlignedDispatch.select_value data w period entries weightsFit]
  cases picked : GuardedAlignedEdgeFamily.short data.adjacency w <;>
    simp only [complete,GuardedAlignedEdgeFamily.cuts,picked]

theorem draw_value {n width : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n) (tape : Bits)
    (period : value data.periodBits = RationalComputedPotential.period w)
    (entries : data.entries = (MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width) :
    (draw data w tape).frame =
      (DefaultFamilySampler.draw (GuardedAlignedEdgeFamily.cuts data.adjacency w)
        (GuardedAlignedEdgeFamily.cuts_spec data.adjacency w).1 tape).bind
        (fun ((cut,defaulted),remaining) => writeFrame (StoredCorridorMaskBitDraw.encodeCut cut) defaulted remaining) := by
  unfold draw
  dsimp only
  rw [complete_value data w period entries weightsFit]
  exact drawFamily_value _ _ _ (GuardedAlignedEdgeFamily.cuts_spec data.adjacency w).1

def drawSource (source tape : Bits) : Option (Σ _ : ℕ, Run) × Nat :=
  let prepared := MeasuredDistanceCoordinates.prepareRetainedWithWeights source
  (prepared.1.map (fun ⟨n,w,data⟩ => ⟨n,draw data w tape⟩),prepared.2)

private theorem retained {source : Bits} {n : Nat} {w : Weights n}
    {data : MeasuredDistanceCoordinates.Retained n}
    (reached : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩) :
    (MeasuredDistanceCoordinates.prepareRetained source).1 = some ⟨n,data⟩ := by
  simpa only [reached,Option.map_some] using
    (congrArg Prod.fst (MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source)).symm

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1.map (fun ⟨n,out⟩ => ⟨n,out.frame⟩) =
      GuardedAlignedDefaultDraw.drawBits source tape := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource, MeasuredDistanceCoordinates.prepareRetainedWithWeights_value, decoded, Option.map_none,
      GuardedAlignedDefaultDraw.drawBits, GuardedAlignedDefaultDraw.draw]
  | some original =>
    obtain ⟨n,A,w⟩ := original
    have existsData : ∃ data : MeasuredDistanceCoordinates.Retained n,
        (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩ := by
      rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_some]
      exact ⟨_,rfl⟩
    obtain ⟨data,reached⟩ := existsData
    obtain ⟨adjacency,period,entries⟩ := MeasuredDistanceCoordinates.prepareRetained_cells (retained reached) decoded
    have same := draw_value data w tape period (by simpa only [adjacency] using entries)
      (MeasuredRescaleWire.unpack_fields decoded).2
    simp only [drawSource, reached, Option.map_some, same, adjacency, writeFrame,
      GuardedAlignedDefaultDraw.drawBits, GuardedAlignedDefaultDraw.draw, decoded]

private theorem drawFamily_paid {n slots : Nat} (cuts : List (Finset (Edge n))) (work : Nat) (tape : Bits)
    (length : cuts.length ≤ slots) :
    (drawFamily cuts work tape).recorded ≤
      work + sampleBudget slots + MeasuredLiteralCutMask.budget n + MeasuredCorridorMaskOutput.budget n := by
  by_cases positive : 0 < cuts.length
  · let sampled := MeasuredDefaultFamilySampler.draw cuts positive tape
    have widthOfTrials : FairBitWords.width cuts.length ≤ slots+1 := by
      unfold FairBitWords.width
      exact Nat.add_le_add_right ((Nat.log2_le_self _).trans length) 1
    have sampleFee : sampled.2 ≤ sampleBudget slots :=
      (MeasuredDefaultFamilySampler.draw_paid cuts positive tape).trans (by
        unfold sampleBudget BinaryFamilySampler.budget BinaryFamilySampler.listCharge
        gcongr)
    rw [drawFamily,dite_eq_left positive]
    change (match sampled.1 with
      | none => Run.mk none work sampled.2 0
      | some ((cut,defaulted),remaining) =>
        let mask := MeasuredLiteralCutMask.encode cut
        Run.mk (writeFrame mask.1 defaulted remaining) work sampled.2 mask.2).recorded ≤ _
    cases picked : sampled.1 with
    | none =>
      simp only [Run.recorded,Option.map_none,Option.getD_none,Nat.add_zero]
      omega
    | some out =>
      obtain ⟨⟨cut,defaulted⟩,remaining⟩ := out
      have mask := MeasuredLiteralCutMask.encode_paid cut
      have writer := writeFrame_paid (MeasuredLiteralCutMask.encode cut).1 defaulted remaining
      simp only [Run.recorded]
      omega
  · simp only [drawFamily,dite_eq_right positive,Run.recorded,Option.map_none,Option.getD_none,Nat.add_zero]
    omega

theorem draw_paid {n width slots : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (w : Weights n) (tape : Bits) (period : value data.periodBits = RationalComputedPotential.period w)
    (entries : data.entries = (MeasuredDistanceCoordinates.build data.adjacency w data.periodBits).1)
    (widthEnough : 4 ≤ width) (periodFit : data.periodBits.length ≤ width)
    (coordsFit : ∀ u v, ((data.entries.get u).get v).2.size ≤ width)
    (weightsFit : ∀ u v : Fin n, StoredBounded ((w.get u).get v) width)
    (length : (GuardedAlignedEdgeFamily.cuts data.adjacency w).length ≤ slots) :
    (draw data w tape).recorded ≤
      MeasuredGuardedAlignedDispatch.selectBudget n width + sampleBudget slots +
        MeasuredLiteralCutMask.budget n + MeasuredCorridorMaskOutput.budget n := by
  let selected := MeasuredGuardedAlignedDispatch.select data w
  have fits : (complete data w selected.1).length ≤ slots := by
    rw [complete_value data w period entries weightsFit]
    exact length
  have recorded := drawFamily_paid (complete data w selected.1) selected.2 tape fits
  have charge := MeasuredGuardedAlignedDispatch.select_paid data w period widthEnough periodFit coordsFit weightsFit
  exact recorded.trans (by gcongr)

private theorem mask_mono {n m : Nat} (dim : n ≤ m) :
    MeasuredLiteralCutMask.budget n ≤ MeasuredLiteralCutMask.budget m := by
  unfold MeasuredLiteralCutMask.budget StoredCorridorCutMask.addEdgeBudget EncodedRoundingInput.arrayBound
    MeasuredDirectDemandMask.comparisonCap
  gcongr

private theorem writer_mono {n m : Nat} (dim : n ≤ m) :
    MeasuredCorridorMaskOutput.budget n ≤ MeasuredCorridorMaskOutput.budget m := by
  unfold MeasuredCorridorMaskOutput.budget EncodedRoundingInput.arrayBound
    AddressedVectorSetup.readManyBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

def sourceBudget (length : Nat) : Nat :=
  MeasuredGuardedAlignedDispatch.sourceBudget length +
    sampleBudget (AddressedResidualDefaultTapeBudget.familyBudget length) +
    MeasuredLiteralCutMask.budget length + MeasuredCorridorMaskOutput.budget length

theorem drawSource_paid (source tape : Bits) :
    recordedTotal (drawSource source tape) ≤ sourceBudget source.length := by
  have construction := MeasuredGuardedAlignedDispatch.build_paid source
  cases prepared : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 with
  | none =>
    simp only [MeasuredGuardedAlignedDispatch.build,prepared] at construction
    simp only [drawSource,prepared,recordedTotal,Option.map_none,Option.getD_none,Nat.add_zero,sourceBudget]
    omega
  | some tagged =>
    obtain ⟨n,w,data⟩ := tagged
    have literal : ∃ A : Adjacency n, MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩ := by
      rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value] at prepared
      obtain ⟨original,decoded,matching⟩ := Option.map_eq_some_iff.mp prepared
      obtain ⟨m,A,v⟩ := original
      cases matching
      exact ⟨A,decoded⟩
    obtain ⟨A,decoded⟩ := literal
    obtain ⟨adjacency,period,entries⟩ := MeasuredDistanceCoordinates.prepareRetained_cells (retained prepared) decoded
    let selected := MeasuredGuardedAlignedDispatch.select data w
    have family : complete data w selected.1 = GuardedAlignedEdgeFamily.cuts A w := by
      rw [show complete data w selected.1 = GuardedAlignedEdgeFamily.cuts data.adjacency w from
        complete_value data w period (by simpa only [adjacency] using entries)
          (MeasuredRescaleWire.unpack_fields decoded).2, adjacency]
    have length : (complete data w selected.1).length ≤ AddressedResidualDefaultTapeBudget.familyBudget source.length := by
      rw [family]
      exact GuardedAlignedDefaultDraw.family_length_le decoded
    have drawFee := drawFamily_paid (complete data w selected.1) selected.2 tape length
    have dim := (MeasuredRescaleWire.unpack_fields decoded).1
    have mask := mask_mono dim
    have writer := writer_mono dim
    simp only [MeasuredGuardedAlignedDispatch.build,prepared] at construction
    simp only [drawSource,prepared,recordedTotal,Option.map_some,Option.getD_some,sourceBudget]
    change (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 + (draw data w tape).recorded ≤ _
    change (draw data w tape).recorded ≤ _ at drawFee
    change (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).2 + selected.2 ≤ _ at construction
    omega

noncomputable def literalLaw (n : Nat) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape (AddressedResidualDefaultTapeBudget.tapeBudget source.length)).map
    (fun tape => AddressedResidualDefaultReadback.decode n
      ((drawSource source tape).1.map (fun ⟨m,result⟩ => ⟨m,result.frame⟩)))

theorem literalLaw_eq (n : Nat) (source : Bits) : literalLaw n source = GuardedAlignedDefaultDraw.literalLaw n source := by
  simp only [literalLaw,GuardedAlignedDefaultDraw.literalLaw,drawSource_value]

abbrev Fallback := ∀ {n : Nat}, Adjacency n → Weights n → List (Finset (Edge n)) × Nat

private def completeWithWork (fallback : Fallback) {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) (w : Weights n)
    (short : Option (List (Finset (Edge n)))) : List (Finset (Edge n)) × Nat :=
  match short with
  | none => fallback data.adjacency w
  | some cuts => (cuts,0)

private theorem completeWithWork_value (fallback : Fallback) {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (w : Weights n) (short : Option (List (Finset (Edge n))))
    (value : (fallback data.adjacency w).1 = RationalOriginalEdgeSampler.cuts data.adjacency w) :
    (completeWithWork fallback data w short).1 = complete data w short := by
  cases short with
  | none => exact value
  | some cuts => rfl

private theorem completeWithWork_paid (fallback : Fallback) {n cap : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (w : Weights n) (short : Option (List (Finset (Edge n)))) (fee : (fallback data.adjacency w).2 ≤ cap) :
    (completeWithWork fallback data w short).2 ≤ cap := by
  cases short with
  | none => exact fee
  | some cuts => exact Nat.zero_le _

private def drawWithWork (fallback : Fallback) {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (w : Weights n) (tape : Bits) : Run × Nat :=
  let selected := MeasuredGuardedAlignedDispatch.select data w
  let reached := completeWithWork fallback data w selected.1
  (drawFamily reached.1 selected.2 tape,reached.2)

private theorem drawWithWork_value (fallback : Fallback) {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (w : Weights n) (tape : Bits)
    (value : (fallback data.adjacency w).1 = RationalOriginalEdgeSampler.cuts data.adjacency w) :
    (drawWithWork fallback data w tape).1 = draw data w tape := by
  simp only [drawWithWork,draw,completeWithWork_value fallback data w _ value]

/-- Keep the literal draw and its original work counters. When the short
guard refuses, add a separate counter for reached rational elimination. -/
def drawWithEliminationWork {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (w : Weights n) (tape : Bits) : Run × Nat :=
  drawWithWork RationalEliminationFamilyDispatch.cuts data w tape

theorem drawWithEliminationWork_value {n : Nat} (data : MeasuredDistanceCoordinates.Retained n)
    (w : Weights n) (tape : Bits) : (drawWithEliminationWork data w tape).1 = draw data w tape :=
  drawWithWork_value _ data w tape (RationalEliminationFamilyDispatch.cuts_value ..)

def drawSourceWithWork (fallback : Fallback) (source tape : Bits) : (Option (Σ _ : ℕ, Run) × Nat) × Nat :=
  let prepared := MeasuredDistanceCoordinates.prepareRetainedWithWeights source
  match prepared.1 with
  | none => ((none,prepared.2),0)
  | some ⟨n,w,data⟩ =>
    let reached := drawWithWork fallback data w tape
    ((some ⟨n,reached.1⟩,prepared.2),reached.2)

theorem drawSourceWithWork_value (fallback : Fallback) (source tape : Bits)
    (value : ∀ {n} (A : Adjacency n) (w : Weights n), (fallback A w).1 = RationalOriginalEdgeSampler.cuts A w) :
    (drawSourceWithWork fallback source tape).1 = drawSource source tape := by
  unfold drawSourceWithWork drawSource
  dsimp only
  cases decoded : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 with
  | none => rfl
  | some frame =>
    obtain ⟨n,w,data⟩ := frame
    simp only [Option.map_some,drawWithWork_value fallback data w tape (value ..)]

theorem drawSourceWithWork_onDecoded_paid (fallback : Fallback) {source tape : Bits} {n cap : Nat}
    {A : Adjacency n} {w : Weights n} (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (paid : (fallback A w).2 ≤ cap) : (drawSourceWithWork fallback source tape).2 ≤ cap := by
  have reached : ∃ data : MeasuredDistanceCoordinates.Retained n,
      (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩ := by
    rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_some]
    exact ⟨_,rfl⟩
  obtain ⟨data,prepared⟩ := reached
  obtain ⟨adjacency,_,_⟩ := MeasuredDistanceCoordinates.prepareRetained_cells (retained prepared) decoded
  unfold drawSourceWithWork drawWithWork
  dsimp only
  rw [prepared]
  apply completeWithWork_paid
  rw [adjacency]
  exact paid

/-- The additional counter covers elimination only. Oracle cut search,
history generation and physical arithmetic time are separate costs. -/
def drawSourceWithEliminationWork (source tape : Bits) : (Option (Σ _ : ℕ, Run) × Nat) × Nat :=
  drawSourceWithWork RationalEliminationFamilyDispatch.cuts source tape

theorem drawSourceWithEliminationWork_value (source tape : Bits) :
    (drawSourceWithEliminationWork source tape).1 = drawSource source tape :=
  drawSourceWithWork_value _ source tape RationalEliminationFamilyDispatch.cuts_value

theorem drawSourceWithEliminationWork_paid (source tape : Bits) :
    (drawSourceWithEliminationWork source tape).2 ≤ RationalInstanceEdgeFactor.eliminationBudget source.length := by
  unfold drawSourceWithEliminationWork drawSourceWithWork
  dsimp only
  cases decoded : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 with
  | none => simpa only [decoded] using Nat.zero_le (RationalInstanceEdgeFactor.eliminationBudget source.length)
  | some frame =>
    obtain ⟨n,w,data⟩ := frame
    refine (completeWithWork_paid RationalEliminationFamilyDispatch.cuts data w
      (MeasuredGuardedAlignedDispatch.select data w).1 (RationalEliminationFamilyDispatch.cuts_elimination_paid ..)).trans ?_
    rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value] at decoded
    obtain ⟨original,unpacked,matching⟩ := Option.map_eq_some_iff.mp decoded
    obtain ⟨m,A,v⟩ := original
    cases matching
    exact RationalInstanceEdgeFactor.eliminationBudget_mono (MeasuredRescaleWire.unpack_fields unpacked).1

/-- The added fee charges encoding and scalar binary operations in any
reached factor query. Cut-oracle and family construction are separate. -/
def drawSourceWithBinaryWork (source tape : Bits) : (Option (Σ _ : ℕ, Run) × Nat) × Nat :=
  drawSourceWithWork RationalEliminationFamilyDispatch.cutsWithBinaryWork source tape

theorem drawSourceWithBinaryWork_value (source tape : Bits) :
    (drawSourceWithBinaryWork source tape).1 = drawSource source tape :=
  drawSourceWithWork_value _ source tape RationalEliminationFamilyDispatch.cutsWithBinaryWork_value

theorem drawSourceWithBinaryWork_paid {source tape : Bits} {n a : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (positive : 1 ≤ a)
    (fits : ∀ e, RationalEliminationScalarBounds.Bounded a (RationalEdgeDecomposition.originalWeight A w e : ℚ)) :
    (drawSourceWithBinaryWork source tape).2 ≤ RationalEliminationFamilyDispatch.binaryCutsBudget A w a := by
  have reached : ∃ data : MeasuredDistanceCoordinates.Retained n,
      (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 = some ⟨n,w,data⟩ := by
    rw [MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,decoded,Option.map_some]
    exact ⟨_,rfl⟩
  obtain ⟨data,prepared⟩ := reached
  obtain ⟨adjacency,_,_⟩ := MeasuredDistanceCoordinates.prepareRetained_cells (retained prepared) decoded
  unfold drawSourceWithBinaryWork drawSourceWithWork
  dsimp only
  rw [prepared]
  apply completeWithWork_paid
  rw [adjacency]
  exact RationalEliminationFamilyDispatch.cutsWithBinaryWork_paid A w positive fits

private theorem literal_weights_bound {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (e : Edge n) :
    RationalEliminationScalarBounds.Bounded (2^source.length) (RationalEdgeDecomposition.originalWeight A w e : ℚ) := by
  unfold RationalEdgeDecomposition.originalWeight
  split
  · let fraction := w[e.1.val][e.2.val]
    have stored := (MeasuredRescaleWire.unpack_fields decoded).2 e.1 e.2
    have numerator := (BinaryArithmetic.value_lt fraction.num).le.trans (Nat.pow_le_pow_right (by decide) stored.1)
    have denominator := (BinaryArithmetic.value_lt fraction.den).le.trans (Nat.pow_le_pow_right (by decide) stored.2)
    change RationalEliminationScalarBounds.Bounded _ ((BinaryRational.decode fraction).value : ℚ)
    simp only [RawNonnegativeRational.Code.value,BinaryRational.decode,NNRat.cast_div,NNRat.cast_natCast]
    exact RationalEliminationScalarBounds.naturalQuotient fraction.den_pos numerator denominator
  · rw [NNRat.cast_zero]
    exact RationalEliminationScalarBounds.zero (Nat.pow_pos (by decide))

theorem drawSourceWithBinaryWork_literal_paid {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (drawSourceWithBinaryWork source tape).2 ≤ RationalEliminationFamilyDispatch.binaryCutsBudget A w (2^source.length) :=
  drawSourceWithBinaryWork_paid decoded (Nat.one_le_pow _ _ (by decide)) (literal_weights_bound decoded)

theorem drawSourceWithBinaryWork_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSourceWithBinaryWork source tape).2 = 0 := by
  simp only [drawSourceWithBinaryWork,drawSourceWithWork,MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,
    invalid,Option.map_none]

/-- A source-only bound on the added scalar binary fee. It allows the
exhaustive fallback and imposes no graph or tape premise. -/
def binaryEliminationSourceBudget (length : Nat) : Nat :=
  RationalInstanceEdgeFactor.binaryEliminationSizeBudget length (2*2^length)

theorem drawSourceWithBinaryWork_source_paid (source tape : Bits) :
    (drawSourceWithBinaryWork source tape).2 ≤ binaryEliminationSourceBudget source.length := by
  cases parsed : MeasuredRescaleWire.unpack source with
  | none => rw [drawSourceWithBinaryWork_invalid parsed]; exact Nat.zero_le _
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    exact ((drawSourceWithBinaryWork_literal_paid parsed).trans (RationalEliminationFamilyDispatch.binaryCutsBudget_le_size A w _)).trans
      (RationalInstanceEdgeFactor.binaryEliminationSizeBudget_mono (MeasuredRescaleWire.unpack_fields parsed).1 (le_refl _))

end DirectedFlowCutGap.MeasuredGuardedAlignedDraw
