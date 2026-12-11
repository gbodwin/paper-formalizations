import DirectedFlowCutGap.MeasuredFallbackPackedBankDraw
import DirectedFlowCutGap.MeasuredFallbackSequentialMass

/-! Use the ordered sequential mass scan in the literal fallback while
retaining all choices, output fields and the unread tape. -/
namespace DirectedFlowCutGap.MeasuredFallbackSequentialDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackSequentialMass (backend)
open MeasuredFallbackBitAddressedDraw

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) := cutsUsing backend A w

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = (MeasuredFallbackPackedBankDraw.cuts A w).1 :=
  ((cutsUsing_value backend A w).trans (MeasuredFallbackBitAddressedDraw.cuts_value A w).symm).trans
    (MeasuredFallbackPackedBankDraw.cuts_value A w).symm

def drawSource (source tape : Bits) := drawSourceUsing backend source tape

theorem drawSource_value (source tape : Bits) :
    (drawSource source tape).1 = (MeasuredFallbackPackedBankDraw.drawSource source tape).1 :=
  ((drawSourceUsing_value backend source tape).trans
      (MeasuredFallbackBitAddressedDraw.drawSource_value source tape).symm).trans
    (MeasuredFallbackPackedBankDraw.drawSource_value source tape).symm

theorem drawSource_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (drawSource source tape).2 = 0 :=
  drawSourceUsing_invalid backend invalid

def sourceBudget (length : Nat) : Nat := sourceBudgetUsing backend length

theorem cuts_source_paid {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (cuts A w).2 ≤ sourceBudget source.length :=
  cutsUsing_source_paid backend decoded

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+sourceBudget source.length :=
  drawSourceUsing_total_paid backend source tape

end DirectedFlowCutGap.MeasuredFallbackSequentialDraw
