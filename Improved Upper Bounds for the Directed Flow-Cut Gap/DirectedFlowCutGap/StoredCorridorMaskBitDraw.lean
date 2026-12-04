import DirectedFlowCutGap.MeasuredFamilySampler
import DirectedFlowCutGap.MeasuredCorridorMaskOutput
import DirectedFlowCutGap.StoredCorridorMaskedSelected

namespace DirectedFlowCutGap.StoredCorridorMaskBitDraw

open BinaryArithmetic (Bits)
open StoredCorridorCutMask (Mask toCut)
open RationalExactEdgeOracle (Edge)
open EncodedSolverBits (Tape)

structure Output where
  bits : Option Bits
  sampleUnits : ℕ
  writeUnits : ℕ
  remaining : Tape

private def writeSelected {n : ℕ} :
    (Option (Mask n) × ℕ) × Tape → Option Output
  | ((none, fee), remaining) => some ⟨none, fee, 0, remaining⟩
  | ((some mask, fee), remaining) =>
    (MeasuredCorridorMaskOutput.write mask).map
      (fun (bits, paid) => ⟨some bits, fee, paid, remaining⟩)

/-- Sample first, then write only the chosen mask into the literal output. -/
def draw {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) : Option Output :=
  (EncodedSolverBits.run (BinaryFamilySampler.choose masks trials) tape).bind writeSelected

/-- Retain the reached sampling work even when the supplied tape runs out. -/
def drawWithWork {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) : Option Output × ℕ :=
  let sampled := MeasuredFamilySampler.draw masks trials tape
  (sampled.1.bind writeSelected, sampled.2)

theorem drawWithWork_refines {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) :
    (drawWithWork masks trials tape).1 = draw masks trials tape := by
  simp only [drawWithWork, draw, MeasuredFamilySampler.draw_eq]

theorem drawWithWork_paid {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) :
    (drawWithWork masks trials tape).2 ≤
      MeasuredFamilySampler.tapeBudget masks.length trials.size tape.length :=
  MeasuredFamilySampler.draw_paid_by_tape masks trials tape

theorem drawWithWork_complete_fee {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits)
    {output : Output} (completed : (drawWithWork masks trials tape).1 = some output) :
    (drawWithWork masks trials tape).2 = output.sampleUnits := by
  change ((MeasuredFamilySampler.draw masks trials tape).1.bind writeSelected) = some output at completed
  cases ran : (MeasuredFamilySampler.draw masks trials tape).1 with
  | none => simp [ran] at completed
  | some sampled =>
    obtain ⟨⟨selected, fee⟩, remaining⟩ := sampled
    have sameFee := MeasuredFamilySampler.draw_complete_fee masks trials tape ran
    cases selected with
    | none =>
      rw [ran, Option.bind_some] at completed
      change some (⟨none, fee, 0, remaining⟩ : Output) = some output at completed
      cases completed
      exact sameFee
    | some mask =>
      obtain ⟨paid, _, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
      rw [ran, Option.bind_some, writeSelected, wrote, Option.map_some] at completed
      cases completed
      exact sameFee

def observe (n : ℕ) (result : Output) : (Option (Finset (Edge n)) × ℕ) × Tape :=
  let cut := result.bits.bind fun bits => (MeasuredCorridorMaskOutput.read n bits).map toCut
  ((cut, result.sampleUnits), result.remaining)

theorem draw_refines {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) :
    (draw masks trials tape).map (observe n) =
      StoredCorridorMaskedSelected.drawMasks masks trials tape := by
  unfold draw StoredCorridorMaskedSelected.drawMasks
  cases EncodedSolverBits.run (BinaryFamilySampler.choose masks trials) tape with
  | none => rfl
  | some sample =>
    obtain ⟨⟨selected, fee⟩, remaining⟩ := sample
    cases selected with
    | none => rfl
    | some mask =>
      obtain ⟨paid, _, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
      have decoded := MeasuredCorridorMaskOutput.read_write mask _ _ wrote
      simp only [Option.bind_some, writeSelected, wrote, Option.map_some, observe, decoded]

theorem draw_write_paid {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits)
    {result : Output} (drawn : draw masks trials tape = some result) :
    result.writeUnits ≤ MeasuredCorridorMaskOutput.budget n := by
  unfold draw at drawn
  cases ran : EncodedSolverBits.run (BinaryFamilySampler.choose masks trials) tape with
  | none => simp [ran] at drawn
  | some sample =>
    obtain ⟨⟨selected, fee⟩, remaining⟩ := sample
    cases selected with
    | none =>
      simp only [ran] at drawn
      change some (⟨none, fee, 0, remaining⟩ : Output) = some result at drawn
      cases drawn
      exact Nat.zero_le _
    | some mask =>
      obtain ⟨paid, within, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
      simp only [ran] at drawn
      rw [Option.bind_some, writeSelected, wrote, Option.map_some] at drawn
      cases drawn
      exact within

end DirectedFlowCutGap.StoredCorridorMaskBitDraw
