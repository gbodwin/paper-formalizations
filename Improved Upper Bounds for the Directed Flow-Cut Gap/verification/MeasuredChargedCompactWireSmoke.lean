import DirectedFlowCutGap.MeasuredChargedCompactWire

open DirectedFlowCutGap
open BinaryRational (Fraction one zero)

private def dense : BinaryFractionalWalkOracle.Adjacency 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def denseWeights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u == 0 && v == 1 then zero else one

private def triangleArc (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

private def triangle : BinaryFractionalWalkOracle.Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => triangleArc u v

private def half : Fraction := ⟨(2^79 : Nat).bits,(2^80 : Nat).bits,by
  rw [BinaryArithmetic.value_bits]
  decide⟩

private def triangleWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if triangleArc u v then half else zero

private def triangleFrame : List Bool := MeasuredRescaleWire.encode triangle triangleWeights
private def two : List Bool := (2 : Nat).bits

private def side : Nat := 2^90+3
private def row : Nat := 2^89+7
private def column : Nat := 2^87+2
private def address : Fin (side*side) := ⟨row*side+column,by decide⟩

private def checkGrid : IO Unit := do
  let actual := MeasuredGridIndexSplit.split address
  unless actual.1.1.val == row && actual.1.2.val == column &&
      actual.2 ≤ MeasuredGridIndexSplit.budget side.size do
    throw (IO.userError "wide grid index readback or budget failed")
  IO.println s!"PASS measured binary grid split recovers row and column at {actual.2} recorded units"
  let original : Finset (Fin 3 × Fin 3) := {(0,1),(2,0)}
  let expected : List (Fin (3*3)) := [1,6]
  let keys := MeasuredCanonicalCompactionIO.readKey (DirectDemandWire.mask original)
  let rows := MeasuredCanonicalCompactionIO.reconstruct expected (by decide)
  unless keys.1 == expected && rows.1.edges == original &&
      keys.2 ≤ MeasuredCanonicalCompactionIO.readBudget 3 2 do
    throw (IO.userError "canonical signature or reconstructed actual cut disagrees")
  IO.println s!"PASS measured canonical mask reads and reconstruction keep both original arcs at {keys.2} and {rows.2} work"

private def checkFrames (label : String) (source bound tape : List Bool) : IO Unit := do
  let plain := MeasuredChargedCompactWire.run source bound 1 tape
  let linear := MeasuredChargedCompactWire.runLinear source bound 1 tape
  let prior := MeasuredCompactOriginalWire.run source bound 1 tape
  let priorLinear := MeasuredCompactLinearWire.run source bound 1 tape
  unless plain.1 == prior.1 && linear.1 == priorLinear.1 do
    throw (IO.userError "the measured index split changed a serialized frame")
  unless plain.2 ≤ MeasuredChargedCompactWire.budget source.length bound.length 1 tape.length &&
      linear.2 ≤ MeasuredChargedCompactWire.linearBudget source.length bound.length 1 tape.length do
    throw (IO.userError "measured index work exceeded the literal polynomial budget")
  IO.println s!"PASS {label} preserves serialized bytes at {plain.2} and {linear.2} recorded units"

def main : IO Unit := do
  checkGrid
  checkFrames "wide triangle success" triangleFrame two [false,false,true,false]
  checkFrames "wide triangle rejection" triangleFrame two [true,true,false,true]
  checkFrames "wide triangle depletion" triangleFrame two [false]
  checkFrames "insufficient allowance" triangleFrame (1 : Nat).bits [false,false]
  checkFrames "dense allowance one" (MeasuredRescaleWire.encode dense denseWeights) (1 : Nat).bits [false,false,true]
  checkFrames "invalid encoding" [] two [false,false]
  let zero : BinaryFractionalWalkOracle.Adjacency 0 := #v[]
  let zeroWeights : RationalEdgeThresholds.Weights 0 := #v[]
  let zeroBits := MeasuredRescaleWire.encode zero zeroWeights
  checkFrames "valid empty graph and linear support refusal" zeroBits (0 : Nat).bits [false,false]
