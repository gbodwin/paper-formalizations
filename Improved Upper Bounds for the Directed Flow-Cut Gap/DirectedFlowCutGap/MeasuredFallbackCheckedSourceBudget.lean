import DirectedFlowCutGap.MeasuredFallbackBinarySourceBudget
import DirectedFlowCutGap.MeasuredFallbackCheckedConstruction

/-! Add the checked support preparation to the source-length budget. -/
namespace DirectedFlowCutGap.MeasuredFallbackCheckedSourceBudget

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackBinaryConstruction (ordinaryWidth)
open MeasuredFallbackCheckedConstruction (processedWidth drawSource)
open MeasuredFallbackFactorSearch (checkedSupportBudget)
open MeasuredFallbackSourceBudget (tableEnvelope tableEnvelope_le)

private def supportWidth (length : Nat) : Nat :=
  max (ordinaryWidth length length) (processedWidth length length)

private theorem ordinaryWidth_le {n length : Nat} (dim : n ≤ length) :
    ordinaryWidth n length ≤ supportWidth length :=
  (MeasuredFallbackBinarySourceBudget.ordinaryWidth_mono dim).trans (le_max_left ..)

private theorem processedWidth_le {n length : Nat} (dim : n ≤ length) :
    processedWidth n length ≤ supportWidth length := by
  have threshold := Nat.add_le_add_right (Nat.mul_le_mul_left 2 dim) 2
  exact (Nat.add_le_add_right (max_le_max threshold (le_refl length)) 4).trans (le_max_right ..)

def budget (length : Nat) : Nat :=
  MeasuredFallbackBinarySourceBudget.budget length+tableEnvelope length (supportWidth length) checkedSupportBudget

private theorem decoded_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    MeasuredFallbackCheckedConstruction.budget A w source.length ≤ budget source.length := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have ordinary := Nat.add_le_add (MeasuredFallbackBinarySourceBudget.ordinaryBudget_le decoded)
    (tableEnvelope_le dim (ordinaryWidth_le dim) checkedSupportBudget)
  have processed := Nat.add_le_add (MeasuredFallbackBinarySourceBudget.processedBudget_le decoded)
    (tableEnvelope_le dim (processedWidth_le dim) checkedSupportBudget)
  exact max_le ordinary processed

theorem drawSource_paid (source tape : Bits) :
    (drawSource source tape).2 ≤ budget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [MeasuredFallbackCheckedConstruction.drawSource_invalid decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    exact (MeasuredFallbackCheckedConstruction.drawSource_paid decoded).trans (decoded_paid decoded)

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+budget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← MeasuredFallbackCheckedConstruction.drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackCheckedSourceBudget
