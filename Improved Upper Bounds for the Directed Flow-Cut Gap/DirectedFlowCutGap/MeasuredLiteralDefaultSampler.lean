import DirectedFlowCutGap.AddressedResidualDefaultTapeBudget
import DirectedFlowCutGap.MeasuredDefaultFamilySampler
import DirectedFlowCutGap.MeasuredLiteralCutMask
import DirectedFlowCutGap.MeasuredResidualDefaultSetup
import DirectedFlowCutGap.MeasuredResidualClusterWire

/-! Keep the literal cut and suffix while recording the reached execution. -/
namespace DirectedFlowCutGap.MeasuredLiteralDefaultSampler

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open StoredCorridorCutMask (Mask)
open AddressedResidualDefaultSampler (BitFrame)

structure Run where
  frame : Option BitFrame
  setupWork : ℕ
  sampleWork : ℕ
  maskWork : ℕ

private def writeFrame {n : ℕ} (mask : Mask n) (defaulted : Bool) (remaining : EncodedSolverBits.Tape) :
    Option BitFrame :=
  (MeasuredCorridorMaskOutput.write mask).map fun (bits,fee) => ⟨bits,defaulted,fee,remaining⟩

private theorem writeFrame_paid {n : ℕ} (mask : Mask n) (defaulted : Bool) (remaining : EncodedSolverBits.Tape) :
    ((writeFrame mask defaulted remaining).map BitFrame.writerWork).getD 0 ≤ MeasuredCorridorMaskOutput.budget n := by
  obtain ⟨fee, bound, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  simpa only [writeFrame, wrote, Option.map_some, Option.getD_some] using bound

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Run :=
  let setup := MeasuredResidualDefaultSetup.prepare A w
  match setup.1 with
  | some paid =>
    let mask := MeasuredResidualClusterWire.flatten paid
    ⟨writeFrame mask.1 false (tape,0),setup.2,0,mask.2⟩
  | none =>
    let family := RationalOriginalEdgeSampler.cuts A w
    let sampled := MeasuredDefaultFamilySampler.draw family (RationalOriginalEdgeSampler.cuts_spec A w).1 tape
    match sampled.1 with
    | none => ⟨none,setup.2,sampled.2,0⟩
    | some ((cut,defaulted),remaining) =>
      let mask := MeasuredLiteralCutMask.encode cut
      ⟨writeFrame mask.1 defaulted remaining,setup.2,sampled.2,mask.2⟩

private theorem draw_value {n width : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (draw A w tape).frame =
      (match AddressedResidualDefaultSampler.shortcut A w with
      | some cut => some ((cut,false),(tape,0))
      | none => DefaultFamilySampler.draw (RationalOriginalEdgeSampler.cuts A w)
          (RationalOriginalEdgeSampler.cuts_spec A w).1 tape).bind
      (fun ((cut,defaulted),remaining) =>
        writeFrame (StoredCorridorMaskBitDraw.encodeCut cut) defaulted remaining) := by
  have same := (MeasuredResidualDefaultSetup.prepare_value A w fit).symm
  cases selected : (MeasuredResidualDefaultSetup.prepare A w).1 with
  | some paid =>
    have mask : (MeasuredResidualClusterWire.flatten paid).1 =
        StoredCorridorMaskBitDraw.encodeCut (MeasuredCommonArcs.maskSupport paid) :=
      MeasuredLiteralCutMask.cut_injective ((MeasuredResidualClusterWire.flatten_value paid).trans
        (StoredCorridorMaskBitDraw.encodeCut_value (MeasuredCommonArcs.maskSupport paid)).symm)
    rw [selected, Option.map_some] at same
    rw [same]
    simp only [draw, selected, Option.bind_some, mask]
  | none =>
    rw [selected, Option.map_none] at same
    simp only [draw, selected, same, MeasuredDefaultFamilySampler.draw_eq]
    cases picked : DefaultFamilySampler.draw (RationalOriginalEdgeSampler.cuts A w)
        (RationalOriginalEdgeSampler.cuts_spec A w).1 tape with
    | none => rfl
    | some out =>
      obtain ⟨⟨cut,defaulted⟩,remaining⟩ := out
      simp only [Option.bind_some, MeasuredLiteralCutMask.encode_value]

def drawSource (source tape : Bits) : Option (Σ _ : ℕ, Run) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w tape⟩),parsed.2)

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1.map (fun ⟨n,out⟩ => ⟨n,out.frame⟩) =
      AddressedResidualDefaultSampler.drawBits source tape := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_none,
      AddressedResidualDefaultSampler.drawBits, AddressedResidualDefaultSampler.draw]
  | some data =>
    obtain ⟨n,A,w⟩ := data
    have fit (s t : Fin n) := (MeasuredRescaleWire.unpack_fields decoded).2 s t
    simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some,
      AddressedResidualDefaultSampler.drawBits, AddressedResidualDefaultSampler.draw]
    rw [draw_value A w tape fit]
    rfl

def Run.recorded (run : Run) : ℕ :=
  run.setupWork + run.sampleWork + run.maskWork + (run.frame.map BitFrame.writerWork).getD 0

def recordedTotal (out : Option (Σ _ : ℕ, Run) × ℕ) : ℕ :=
  out.2 + (out.1.map (fun ⟨_,run⟩ => run.recorded)).getD 0

def sampleBudget (slots : ℕ) : ℕ :=
  BinaryFamilySampler.budget slots (slots+1) + BinaryFamilySampler.listCharge slots + 3

def drawBudget (n width limit slots : ℕ) : ℕ :=
  MeasuredResidualDefaultSetup.budget n width limit + sampleBudget slots +
    (n*n*14 + EncodedRoundingInput.arrayBound (n*n) + MeasuredLiteralCutMask.budget n) +
    MeasuredCorridorMaskOutput.budget n

theorem draw_paid {n width slots : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits)
    (positive : 1 ≤ width) (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    (length : (RationalOriginalEdgeSampler.cuts A w).length ≤ slots) :
    (draw A w tape).recorded ≤ drawBudget n width
      (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) slots := by
  have setup := MeasuredResidualDefaultSetup.prepare_paid A w positive fit
  cases selected : (MeasuredResidualDefaultSetup.prepare A w).1 with
  | some paid =>
    have mask := MeasuredResidualClusterWire.flatten_paid paid
    have writer := writeFrame_paid (MeasuredResidualClusterWire.flatten paid).1 false (tape,0)
    simp only [draw, selected, Run.recorded, drawBudget]
    omega
  | none =>
    let family := RationalOriginalEdgeSampler.cuts A w
    have nonempty := (RationalOriginalEdgeSampler.cuts_spec A w).1
    let sampled := MeasuredDefaultFamilySampler.draw family nonempty tape
    have widthOfTrials : FairBitWords.width family.length ≤ slots+1 := by
      unfold FairBitWords.width
      exact Nat.add_le_add_right ((Nat.log2_le_self _).trans length) 1
    have sample : sampled.2 ≤ sampleBudget slots :=
      (MeasuredDefaultFamilySampler.draw_paid family nonempty tape).trans (by
        unfold sampleBudget BinaryFamilySampler.budget BinaryFamilySampler.listCharge
        gcongr)
    cases picked : sampled.1 with
    | none =>
      dsimp only [sampled, family] at picked sample
      simp only [draw, selected, picked, Run.recorded, Option.map_none, Option.getD_none, drawBudget,
        Nat.add_zero]
      exact (Nat.add_le_add setup sample).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    | some out =>
      obtain ⟨⟨cut,defaulted⟩,remaining⟩ := out
      have mask := MeasuredLiteralCutMask.encode_paid cut
      have writer := writeFrame_paid (MeasuredLiteralCutMask.encode cut).1 defaulted remaining
      dsimp only [sampled, family] at picked sample
      simp only [draw, selected, picked, Run.recorded, drawBudget]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add setup sample)
        (mask.trans (Nat.le_add_left _ _))) writer

theorem drawSource_recorded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits) :
    recordedTotal (drawSource source tape) ≤ MeasuredRescaleWire.unpackBudget n source.length +
      drawBudget n (source.length+1) (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w))
        (AddressedResidualDefaultTapeBudget.familyBudget source.length) := by
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  have parse := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parse
  simp only [recordedTotal, drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some]
  exact Nat.add_le_add parse (draw_paid A w tape (by omega) fit
    (AddressedResidualDefaultTapeBudget.cuts_length_le decoded))

end DirectedFlowCutGap.MeasuredLiteralDefaultSampler
