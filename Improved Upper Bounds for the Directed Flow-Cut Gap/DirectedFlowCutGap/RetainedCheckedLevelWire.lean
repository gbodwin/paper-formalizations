import DirectedFlowCutGap.RetainedCheckedLevelDraw
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Decode the original graph and a caller-supplied row-major side mask.
The original demand certificate and light-mass condition are checked before
the retained history and finite-tape sampler are reached. -/
namespace DirectedFlowCutGap.RetainedCheckedLevelWire

open scoped NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalCheckedTwoSideOracle (CheckedLevels prepareChecked)
open RationalOriginalEdgeFamily (lightMass)

abbrev Result (n : Nat) := (Option (Finset (Edge n)) × Nat) × EncodedSolverBits.Tape

def side {n : Nat} (labels : Bits) (e : Edge n) : Bool :=
  labels[(finProdFinEquiv e).val]?.getD false

def draw (source labels : Bits) (k trials : Nat) (tape : Bits) : Option (Σ n, Result n) := do
  let ⟨n, (A, w)⟩ ← MeasuredRescaleWire.unpack source
  if labels.length = n * n ∧ 0 < k ∧ lightMass A w 1 k ≤ 1 / 4 then
    let entry ← (prepareChecked A w (side labels)).1
    (RetainedCheckedLevelDraw.draw A w k entry trials tape).map fun outcome => ⟨n, outcome⟩
  else none

theorem draw_invalid {source labels tape : Bits} (k trials : Nat)
    (malformed : MeasuredRescaleWire.unpack source = none) : draw source labels k trials tape = none := by
  simp [draw, malformed]

theorem draw_refuses_labels {source labels tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (k trials : Nat) (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩)
    (wrongLength : labels.length ≠ n * n) : draw source labels k trials tape = none := by
  simp [draw, decoded, wrongLength]

theorem draw_value {source labels tape : Bits} {n k : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, (A, w)⟩) (length : labels.length = n * n)
    (positive : 0 < k) (small : lightMass A w 1 k ≤ 1 / 4) (entry : CheckedLevels n)
    (accepted : (prepareChecked A w (side labels)).1 = some entry) (trials : Nat) :
    draw source labels k trials tape = (RetainedCheckedLevelDraw.draw A w k entry trials tape).map
      (fun outcome => ⟨n, outcome⟩) := by
  have lightBound : lightMass A w 1 k ≤ (4 : ℚ≥0)⁻¹ := by simpa using small
  simp [draw, decoded, length, positive, lightBound, accepted]

end DirectedFlowCutGap.RetainedCheckedLevelWire
