import DirectedFlowCutGap.MeasuredFallbackBinaryConstruction
import DirectedFlowCutGap.MeasuredFallbackSourceBudget

/-! Preserve a literal length bound after adding binary controls and
checked exclusion flags to the original fallback. -/
namespace DirectedFlowCutGap.MeasuredFallbackBinarySourceBudget

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackBinaryConstruction (drawSource ordinaryWidth)
open MeasuredFallbackBinaryHistory (controlWidth originalBudget)
open MeasuredFallbackSourceBudget (originalEnvelopeFor originalEnvelopeFor_le)

private theorem controlWidth_mono {n N : Nat} (dim : n ≤ N) : controlWidth n ≤ controlWidth N := by
  have cells := Nat.mul_le_mul dim dim
  have bound := Nat.add_le_add_right (Nat.add_le_add cells dim) 1
  have sizes := Nat.add_le_add_right (Nat.add_le_add (Nat.size_le_size bound) (Nat.size_le_size dim)) 2
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 sizes) 1

theorem ordinaryWidth_mono {n N inputWidth : Nat} (dim : n ≤ N) :
    ordinaryWidth n inputWidth ≤ ordinaryWidth N inputWidth :=
  max_le_max (max_le_max le_rfl dim) (controlWidth_mono dim)

private theorem visits_mono (n width k factor demands rounds : Nat) :
    Monotone (originalBudget n width k factor demands rounds) := by
  intro a b h
  unfold originalBudget
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h))

def budget (length : Nat) : Nat :=
  max (originalEnvelopeFor originalBudget length (ordinaryWidth length length))
    (MeasuredFallbackSourceBudget.budget length)

private theorem ordinary_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    MeasuredFallbackBinaryConstruction.ordinaryBudget A w source.length ≤
      originalEnvelopeFor originalBudget source.length (ordinaryWidth source.length source.length) := by
  have dim := (MeasuredRescaleWire.unpack_fields decoded).1
  have width : ordinaryWidth n source.length ≤ ordinaryWidth source.length source.length :=
    ordinaryWidth_mono dim
  exact originalEnvelopeFor_le decoded width originalBudget (fun k f d r => visits_mono n _ k f d r)

theorem ordinaryBudget_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    MeasuredFallbackBinaryConstruction.ordinaryBudget A w source.length ≤ budget source.length :=
  (ordinary_le decoded).trans (le_max_left ..)

theorem processedBudget_le {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    MeasuredFallbackConstruction.processedBudget A w source.length ≤ budget source.length :=
  (MeasuredFallbackSourceBudget.processedBudget_le decoded).trans (le_max_right ..)

theorem drawSource_paid (source tape : Bits) :
    (drawSource source tape).2 ≤ budget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [MeasuredFallbackBinaryConstruction.drawSource_invalid decoded]
    exact Nat.zero_le _
  | some input =>
    rcases input with ⟨n,A,w⟩
    exact (MeasuredFallbackBinaryConstruction.drawSource_paid decoded).trans
      (max_le_max (ordinary_le decoded) (MeasuredFallbackSourceBudget.processedBudget_le decoded))

theorem drawSource_total_paid (source tape : Bits) :
    let result := drawSource source tape
    MeasuredLiteralDefaultSampler.recordedTotal result.1+result.2 ≤
      MeasuredGuardedAlignedDraw.sourceBudget source.length+budget source.length := by
  have charged := MeasuredGuardedAlignedDraw.drawSource_paid source tape
  rw [← MeasuredFallbackBinaryConstruction.drawSource_value source tape] at charged
  exact Nat.add_le_add charged (drawSource_paid source tape)

end DirectedFlowCutGap.MeasuredFallbackBinarySourceBudget
