import DirectedFlowCutGap.AddressedOptimalPositiveSupport

open scoped NNRat
open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def fraction (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def bits (m : ℕ) : Bits :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNat m)).1.num

private def chain : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def separated : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val ∧ s.val ≠ 1)

private def original : Weights 4 :=
  Vector.replicate 4 (Vector.replicate 4 (fraction (1/3)))

def main : IO Unit := do
  let sufficient := AddressedOptimalPositiveSupport.search chain original original (fraction 1) (bits 1) (bits 6)
  let thin := AddressedOptimalPositiveSupport.search chain original original (fraction 1) (bits 1) (bits 5)
  let unreachable :=
    AddressedOptimalPositiveSupport.search separated original original (fraction 1) (bits 1) (bits 6)
  unless sufficient.1 && !thin.1 && !unreachable.1 do
    throw (IO.userError "the binary span search must check support and reachability at the exact boundary")
  let budget := AddressedOptimalPositiveSupport.budget 4 3
  unless decide (sufficient.2 ≤ budget) && decide (thin.2 ≤ budget) && decide (unreachable.2 ≤ budget) do
    throw (IO.userError "the binary span and support search exceeded the combined budget")
  IO.println "PASS binary optimized span feeds charged support search at the exact boundary"
