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

/-- Sample first, then write only the chosen mask into the literal output. -/
def draw {n : ℕ} (masks : List (Mask n)) (trials : ℕ) (tape : Bits) : Option Output := do
  let ((selected, fee), remaining) ← EncodedSolverBits.run (BinaryFamilySampler.choose masks trials) tape
  match selected with
  | none => pure ⟨none, fee, 0, remaining⟩
  | some mask =>
    let (bits, paid) ← MeasuredCorridorMaskOutput.write mask
    pure ⟨some bits, fee, paid, remaining⟩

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
      change ((MeasuredCorridorMaskOutput.write mask).bind fun out =>
        some (⟨some out.1, fee, out.2, remaining⟩ : Output)).map (observe n) = _
      simp only [wrote, Option.bind_some, Option.map_some, observe, decoded]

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
      change ((MeasuredCorridorMaskOutput.write mask).bind fun out =>
        some (⟨some out.1, fee, out.2, remaining⟩ : Output)) = some result at drawn
      rw [wrote, Option.bind_some] at drawn
      cases drawn
      exact within

end DirectedFlowCutGap.StoredCorridorMaskBitDraw
