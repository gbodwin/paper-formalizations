import DirectedFlowCutGap.RationalPositiveSupportWire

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

private def original : Weights 4 := Vector.replicate 4 (Vector.replicate 4 (encodeWeight (1/3)))

private def singlePositive : Weights 4 :=
  Vector.ofFn fun _ => Vector.ofFn fun t => if t.val = 2 then encodeWeight 1 else encodeWeight 0

def main : IO Unit := do
  unless RationalPositiveSupportSearch.check chain original singlePositive 1 &&
      !RationalPositiveSupportSearch.check chain original singlePositive 0 do
    throw (IO.userError "the unique threshold path has one positive arc")
  unless RationalPositiveSupportSearch.check chain original original 3 &&
      !RationalPositiveSupportSearch.check chain original original 2 do
    throw (IO.userError "the uniform positive weights must count every chain arc")
  unless !RationalPositiveSupportSearch.check separated original singlePositive 3 do
    throw (IO.userError "an unreachable threshold pair must not supply a path")
  unless (RationalPositiveSupportWire.run [] 1 1).isNone do
    throw (IO.userError "the positive support route must reject a malformed frame")
  IO.println "PASS exact positive-support distances count zeros and exclude unreachable demands"
