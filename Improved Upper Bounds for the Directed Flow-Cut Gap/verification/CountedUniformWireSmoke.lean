import DirectedFlowCutGap.RationalCountedUniformWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let path : Adjacency 4 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1 = t.val)
  let third : Fraction := ⟨[true],[true,true],by decide⟩
  let w : Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val+1 = t.val then third else zero
  let source := MeasuredRescaleWire.encode path w
  let some family := RationalCountedUniformWire.family path w
    | throw (IO.userError "no uniform family at the computed factor")
  unless RationalDirectInstanceFactor.evaluate path w == 1 && family.length == 2 do
    throw (IO.userError "the thirds path should have exact factor one and a two-cut family")
  let mut accepted := 0
  let mut rejected := 0
  for tape in [[false,false,true],[true,false,true],[false,true,true],[true,true,true]] do
    let (output,parseFee) := RationalCountedUniformWire.drawSource source 1 tape
    let some ⟨n,some ((_,drawFee),(unread,used))⟩ := output
      | throw (IO.userError "a sufficient original-input tape failed to complete")
    unless n == 4 && unread == [true] && used == 2 && parseFee > 0 && drawFee > 0 do
      throw (IO.userError "measured source draw returned the wrong suffix or charge")
    match RationalGuardedLargeBudgetEdgeWire.cutOutput 4 output with
    | some C =>
        unless C ∈ family && RationalExactEdgeOracle.checkDemandCut path (RationalEdgeThresholds.demands path w) C do
          throw (IO.userError "a returned cut failed the original demands")
        accepted := accepted+1
    | none => rejected := rejected+1
  unless accepted == 2 && rejected == 2 &&
      (RationalCountedUniformWire.drawSource [] 1 [false,false]).1.isNone do
    throw (IO.userError "the tape enumeration or malformed input check failed")
  IO.println "PASS original encoded thirds path computes factor one and draws two valid cuts and two rejections with the exact tail"
