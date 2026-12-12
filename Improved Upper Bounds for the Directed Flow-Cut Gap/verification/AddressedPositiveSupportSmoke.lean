import DirectedFlowCutGap.AddressedPositiveSupportCheck

open scoped NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def encodeWeight (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def chain : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def separated : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val ∧ s.val ≠ 1)

private def original : Weights 4 :=
  Vector.replicate 4 (Vector.replicate 4 (encodeWeight (1/3)))

private def singlePositive : Weights 4 :=
  Vector.ofFn fun _ => Vector.ofFn fun t => if t.val = 2 then encodeWeight 1 else encodeWeight 0

def main : IO Unit := do
  let admitted := AddressedPositiveSupportCheck.check chain original singlePositive 1
  let refused := AddressedPositiveSupportCheck.check chain original singlePositive 0
  let unreachable := AddressedPositiveSupportCheck.check separated original singlePositive 3
  unless admitted.1 && !refused.1 && !unreachable.1 do
    throw (IO.userError "the charged support check must respect the path cap and reachability")
  let allPositive := AddressedPositiveSupportCheck.check chain original original 3
  let below := AddressedPositiveSupportCheck.check chain original original 2
  unless allPositive.1 && !below.1 do
    throw (IO.userError "the charged support check must count all three positive arcs")
  unless decide (admitted.2 ≤ AddressedPositiveSupportCheck.budget 4 3 1) &&
      decide (refused.2 ≤ AddressedPositiveSupportCheck.budget 4 3 0) &&
      decide (unreachable.2 ≤ AddressedPositiveSupportCheck.budget 4 3 3) do
    throw (IO.userError "a charged support check exceeded its bit budget")
  IO.println "PASS charged positive-support search respects exact path caps, reachability, and bit budget"
