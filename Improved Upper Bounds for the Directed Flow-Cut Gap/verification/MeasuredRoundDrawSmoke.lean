import DirectedFlowCutGap.MeasuredRoundDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open BinaryRational (Fraction)
open MeasuredRescaleWire (encode)
open MeasuredRoundDraw (draw)

private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val+1=v.val)

private def half : Fraction := ⟨[false,true,false],[false,false,true,false],by decide⟩
private def sixth : Fraction := ⟨[true,false],[false,true,true,false],by decide⟩

def main : IO Unit := do
  let w : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val == 0 && t.val == 1 then half else BinaryRational.one
  let result := MeasuredResidualRounds.run (path 3) w 7 3
  let total := (MeasuredResidualRounds.mass (path 3) w).1
  unless total.value == 3/2 && result.1 == 43 && result.2 > 0 &&
      (MeasuredFactorRounds.compute 7 0 total).1 == 1 &&
      (MeasuredFactorRounds.compute 0 3 total).1 == 1 do
    throw (IO.userError "wrong mass, rounded quotient, depth, or zero dispatch")
  IO.println "PASS residual mass excludes nonarcs and ceiling seven thirds at binary depth seven gives 43 rounds"
  let v : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val == t.val then sixth else half
  let q := MeasuredClippedWeights.run v 1
  let r := MeasuredClippedWeights.run v 2
  unless q.1[0][0].num == [] && q.1[0][0].den == [true] &&
      q.1[1][0].num == [true] && q.1[1][0].den == [true] &&
      r.1[1][0].num == [true,true] && r.1[1][0].den == [false,false,true] &&
      q.2 > 0 && r.2 > 0 do
    throw (IO.userError "equality clipping or stored normal forms changed")
  IO.println "PASS exact cutoff equality gives canonical zero and the padded half reencodes as one or three quarters"
  let A := path 2
  let weights : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)
  let source := encode A weights
  let tape := List.replicate 16 true ++ [false,true]
  let old := RowPreparedDraw.draw source tape
  let out := draw source tape
  let charge := MeasuredRoundTrial.added A weights 2 source.length 1
  unless old.1.isSome && out.1 == old.1 && charge > 0 && out.2 == old.2+charge &&
      (draw [] tape) == RowPreparedDraw.draw [] tape && (draw source []).1.isNone do
    throw (IO.userError "unexpected active or skipped fee or result")
  IO.println "PASS the active literal draw pays exactly one added preparation and keeps the output with the same suffix"
