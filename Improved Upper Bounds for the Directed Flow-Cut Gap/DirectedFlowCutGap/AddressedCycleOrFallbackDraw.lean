import DirectedFlowCutGap.AddressedRationalCycleWire
import DirectedFlowCutGap.MachineCheckedInventoryFallback

/-! Prefer the proved short cycle family for an ordered rational cycle.
Other decoded graphs use the original guarded sampler. -/
namespace DirectedFlowCutGap.AddressedCycleOrFallbackDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def written (view : Option (Σ _ : ℕ, MeasuredLiteralDefaultSampler.Run)) : Option Bits :=
  view.bind fun ⟨_,reached⟩ => reached.frame.map (fun frame => frame.bits)

def draw (source tape : Bits) : Option Bits × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+1)
  | some ⟨n,A,w⟩ =>
    let checked := AddressedRationalCycleWire.build n A w
    match checked.1 with
    | some cuts =>
      let sampled := AddressedRationalCycleWire.drawCuts cuts tape
      (sampled.1,parsed.2+checked.2+sampled.2+1)
    | none =>
      let fallback := MachineCheckedInventoryFallback.drawSource source tape
      (written fallback.1.1,parsed.2+checked.2+1+MeasuredLiteralDefaultSampler.recordedTotal fallback.1+fallback.2)

theorem draw_cycle {n : ℕ} {source tape : Bits} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Fin n × Fin n))}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (cycle : (AddressedRationalCycleWire.build n A w).1 = some cuts) :
    draw source tape = AddressedRationalCycleWire.draw source tape := by
  simp only [draw,AddressedRationalCycleWire.draw,MeasuredRescaleWire.unpackPaid_value,decoded,cycle]

theorem draw_fallback {n : ℕ} {source tape : Bits} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (miss : (AddressedRationalCycleWire.build n A w).1 = none) :
    (draw source tape).1 = written (MeasuredGuardedAlignedDraw.drawSource source tape).1 := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,miss,MachineCheckedInventoryFallback.drawSource_value]

theorem draw_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    draw source tape = (none,(MeasuredRescaleWire.unpackPaid source).2+1) := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,invalid]

def budget (source : Bits) : ℕ :=
  let n := ((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0
  AddressedRationalCycleWire.budget n source.length+
    MeasuredGuardedAlignedDraw.sourceBudget source.length+MachineCheckedInventoryFallback.sourceBudget source

theorem draw_paid (source tape : Bits) : (draw source tape).2 ≤ budget source := by
  have cyclePaid := AddressedRationalCycleWire.draw_paid source tape
  have fallbackPaid := MachineCheckedInventoryFallback.drawSource_paid source tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have same : draw source tape = AddressedRationalCycleWire.draw source tape := by
      simp only [draw,AddressedRationalCycleWire.draw,MeasuredRescaleWire.unpackPaid_value,parsed]
    rw [same]
    exact cyclePaid.trans (by unfold budget; dsimp only; omega)
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    cases checked : (AddressedRationalCycleWire.build n A w).1 with
    | some cuts =>
      rw [draw_cycle (tape := tape) parsed checked]
      exact cyclePaid.trans (by unfold budget; dsimp only; omega)
    | none =>
      have checkFee : (AddressedRationalCycleWire.draw source tape).2 =
          (MeasuredRescaleWire.unpackPaid source).2+(AddressedRationalCycleWire.build n A w).2+1 := by
        simp only [AddressedRationalCycleWire.draw,MeasuredRescaleWire.unpackPaid_value,parsed,checked]
      simp only [draw,MeasuredRescaleWire.unpackPaid_value,parsed,checked,budget]
      rw [← checkFee]
      rw [parsed] at cyclePaid
      omega

end DirectedFlowCutGap.AddressedCycleOrFallbackDraw
