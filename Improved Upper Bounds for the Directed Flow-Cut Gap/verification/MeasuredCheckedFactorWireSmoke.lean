import DirectedFlowCutGap.MeasuredCheckedFactorWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredCheckedFactorWire (Oracle run budget threshold)
open MeasuredRescaleWire (encode)

private def chain (n : ℕ) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def unit (n : ℕ) : Weights n := Vector.replicate n (Vector.replicate n BinaryRational.one)

private def invalid : Oracle := fun n _ _ _ _ =>
  if h : 0 < n then
    (⟨[(⟨0,h⟩,⟨0,h⟩)],by exact Nat.mul_pos h h⟩,7)
  else (⟨[],by simp⟩,7)

def main : IO Unit := do
  let frame := encode (chain 7) (unit 7)
  unless (run [] [true] invalid).1.isNone && (run frame [false] invalid).1.isNone do
    throw (IO.userError "a malformed frame or zero multiplier must be rejected")
  unless decide (threshold (chain 2) (unit 2) 1 = {(0,1)}) do
    throw (IO.userError "the threshold comparison must retain equality")
  IO.println "PASS the factor scan rejects malformed frames and zero multipliers and keeps threshold equality"
  let outcome := run frame [true] invalid
  let some ⟨n,(a,L)⟩ := outcome.1 | throw (IO.userError "the path-length fallback must succeed")
  unless L.all (fun X => decide (X.card = 6)) && decide (n = 7 ∧ a = 2 ∧ L.length = 33 ∧
      7 < outcome.2 ∧ outcome.2 ≤ budget frame [true] 7) do
    throw (IO.userError "the failed trial must be followed by the 33 paid cuts at factor two")
  IO.println "PASS the seven-vertex wire recovers from a rejected proposal and returns 33 cuts at parameter two"
