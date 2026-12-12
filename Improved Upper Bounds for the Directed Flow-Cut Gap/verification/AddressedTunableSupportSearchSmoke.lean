import DirectedFlowCutGap.AddressedTunableSupportSearch

open scoped NNRat
open DirectedFlowCutGap
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def fraction (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def bits (n : ℕ) : Bits :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNat n)).1.num

private def chain : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def separated : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val ∧ s.val ≠ 1)

private def original : Weights 4 :=
  Vector.replicate 4 (Vector.replicate 4 (fraction (1/3)))

private def maskBoundary : Weights 4 :=
  Vector.replicate 4 (Vector.ofFn fun t => fraction (if t.val = 0 then 1/16 else
    if t.val = 1 then 1/8 else 1/4))

def main : IO Unit := do
  let mask := AddressedTunableSupportMask.build (bits 4) (bits 1) maskBoundary
  unless value mask.1[0][0].num == 0 && value mask.1[0][1].num == 0 &&
      value mask.1[0][2].num == 1 do
    throw (IO.userError "the support mask must use the strict cutoff")
  let sufficient := AddressedTunableSupportSearch.search chain original (bits 4) (fraction 1) (bits 1) (bits 6)
  let thin := AddressedTunableSupportSearch.search chain original (bits 4) (fraction 1) (bits 1) (bits 5)
  let unreachable :=
    AddressedTunableSupportSearch.search separated original (bits 4) (fraction 1) (bits 1) (bits 6)
  unless sufficient.1 && !thin.1 && !unreachable.1 do
    throw (IO.userError "the direct cutoff mask must preserve exact guard outcomes")
  let budget := AddressedTunableSupportSearch.budget 4 3
  unless decide (sufficient.2 ≤ budget) && decide (thin.2 ≤ budget) && decide (unreachable.2 ≤ budget) do
    throw (IO.userError "the cutoff and support search exceeded their combined budget")
  IO.println "PASS original binary weights determine exact tunable support and preserve the charged search"
