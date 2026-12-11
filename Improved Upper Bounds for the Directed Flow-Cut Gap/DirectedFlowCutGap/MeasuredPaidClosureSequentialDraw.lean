import DirectedFlowCutGap.MeasuredPaidSingletonClosure
import DirectedFlowCutGap.MeasuredFallbackSequentialDraw

/-! Try a certified original-demand singleton before the sequential
literal fallback. Refused inputs keep the prior full optional frame. -/
namespace DirectedFlowCutGap.MeasuredPaidClosureSequentialDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower)
open RationalLooplessResidualSingleton (cut)
open StoredCorridorCutMask (Mask toCut)
open AddressedResidualDefaultSampler (BitFrame)
open ExactFlowCutGap (efg)

private def frames (out : Option (Σ _ : Nat, MeasuredLiteralDefaultSampler.Run)) :
    Option (Σ _ : Nat, Option BitFrame) :=
  out.map fun ⟨n,run⟩ => ⟨n,run.frame⟩

def draw (source tape : Bits) : Option (Σ _ : Nat, Option BitFrame) × Nat :=
  let early := MeasuredPaidSingletonClosure.draw source tape
  let earlyWork := MeasuredLooplessSingletonWire.recordedTotal early
  match early.1 with
  | some ⟨n,frame⟩ => (some ⟨n,some frame⟩,earlyWork)
  | none =>
    let fallback := MeasuredFallbackSequentialDraw.drawSource source tape
    (frames fallback.1.1,earlyWork+MeasuredLiteralDefaultSampler.recordedTotal fallback.1+fallback.2)

theorem draw_early {source tape : Bits} {n : Nat} {frame : BitFrame}
    (selected : (MeasuredPaidSingletonClosure.draw source tape).1 = some ⟨n,frame⟩) :
    draw source tape =
      (some ⟨n,some frame⟩,MeasuredLooplessSingletonWire.recordedTotal (MeasuredPaidSingletonClosure.draw source tape)) := by
  simp only [draw,selected]

theorem draw_fallback {source tape : Bits}
    (refused : (MeasuredPaidSingletonClosure.draw source tape).1 = none) :
    (draw source tape).1 = GuardedAlignedDefaultDraw.drawBits source tape := by
  simp only [draw,refused,frames]
  rw [MeasuredFallbackSequentialDraw.drawSource_value,
    MeasuredFallbackPackedBankDraw.drawSource_value,MeasuredFallbackBitAddressedDraw.drawSource_value]
  exact MeasuredGuardedAlignedDraw.drawSource_value source tape

theorem draw_accepted {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (accepted : ∃ X ⊆ cut A w (certifiedLower A w), Good A w X) :
    ∃ mask : Mask n, ∃ writerFee,
      (draw source tape).1 = some ⟨n,some ⟨mask.toList,false,writerFee,(tape,0)⟩⟩ ∧
      MeasuredCorridorMaskOutput.read n mask.toList = some mask ∧
      toCut mask = cut A w (certifiedLower A w) ∧ Good A w (toCut mask) ∧
      ∀ e, (if e ∈ toCut mask then (1 : ℝ) else 0) ≤
        2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨mask,fee,found,rest⟩ := MeasuredPaidSingletonClosure.draw_accepted decoded accepted
  exact ⟨mask,fee,congrArg Prod.fst (draw_early found),rest⟩

theorem draw_refused {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (exhausted : ¬ ∃ X ⊆ cut A w (certifiedLower A w), Good A w X) :
    (draw source tape).1 = GuardedAlignedDefaultDraw.drawBits source tape :=
  draw_fallback (MeasuredPaidSingletonClosure.draw_refused decoded exhausted)

theorem draw_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    (draw source tape).1 = none := by
  rw [draw_fallback (congrArg Prod.fst (MeasuredPaidSingletonClosure.draw_invalid invalid))]
  simp only [GuardedAlignedDefaultDraw.drawBits,GuardedAlignedDefaultDraw.draw,invalid,Option.map_none]

def sourceBudget (length : Nat) : Nat :=
  MeasuredPaidSingletonClosure.sourceBudget length+
    (MeasuredGuardedAlignedDraw.sourceBudget length+MeasuredFallbackSequentialDraw.sourceBudget length)

theorem draw_paid (source tape : Bits) : (draw source tape).2 ≤ sourceBudget source.length := by
  have early := MeasuredPaidSingletonClosure.draw_paid source tape
  have fallback := MeasuredFallbackSequentialDraw.drawSource_total_paid source tape
  cases picked : (MeasuredPaidSingletonClosure.draw source tape).1 with
  | none =>
    simp only [draw,picked,sourceBudget]
    rw [Nat.add_assoc]
    exact Nat.add_le_add early fallback
  | some entry =>
    obtain ⟨n,frame⟩ := entry
    simp only [draw,picked,sourceBudget]
    exact early.trans (Nat.le_add_right _ _)

end DirectedFlowCutGap.MeasuredPaidClosureSequentialDraw
