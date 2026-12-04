import DirectedFlowCutGap.StoredCorridorMaskedDraw

namespace DirectedFlowCutGap.StoredCorridorFlaggedWire

open BinaryArithmetic (Bits)
open StoredPreparedCutDraw (Draw)
open RationalDemandLightFamily (FlaggedDrawResult tryAutoFlaggedDrawWithWork tryAutoFlaggedDraw
  tryAutoFlaggedDraw_refines)

/-- Decode the source and keep the incurred charges even if the draw is depleted. -/
def drawOnSourceWithWork (k factor trials : ℕ) (source tape : Bits) :
    (Option (Σ n : ℕ, FlaggedDrawResult n)) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, adjacency, weights⟩ =>
    ⟨n, tryAutoFlaggedDrawWithWork adjacency weights k factor trials tape⟩), parsed.2)

def drawOnSource (k factor trials : ℕ) (source tape : Bits) :
    (Option (Σ n : ℕ, Draw n)) × ℕ :=
  let prepared := drawOnSourceWithWork k factor trials source tape
  (prepared.1.map (fun ⟨n, output⟩ => ⟨n, output.drawn⟩), prepared.2)

theorem drawOnSource_refines (k factor trials : ℕ) (source tape : Bits) :
    let earlier := StoredCorridorMaskedDraw.drawOnSource k factor trials source tape
    drawOnSource k factor trials source tape =
      (earlier.1.map (fun ⟨n, _, drawn⟩ => ⟨n, drawn⟩), earlier.2) := by
  unfold drawOnSource drawOnSourceWithWork StoredCorridorMaskedDraw.drawOnSource
  dsimp only
  cases (MeasuredRescaleWire.unpackPaid source).1 with
  | none => rfl
  | some frame =>
    obtain ⟨n, adjacency, weights⟩ := frame
    have same := tryAutoFlaggedDraw_refines adjacency weights k factor trials tape
    simp only [tryAutoFlaggedDraw] at same
    simp only [Option.map_some, StoredCorridorMaskedDraw.drawCut, same]

end DirectedFlowCutGap.StoredCorridorFlaggedWire
