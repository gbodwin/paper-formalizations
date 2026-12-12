import DirectedFlowCutGap.BinaryJointDraw
open DirectedFlowCutGap
open BinaryFamilyAccess (count seek)
open BinaryFamilyDraw (draw)
open BinaryArithmetic (Bits)
open MeasuredRescaleWire (encode)

private def word (k width : ℕ) : Bits :=
  k.bits ++ List.replicate (width - k.bits.length) false

def main : IO Unit := do
  let suffix := [true,false,true]
  for n in List.range 66 do
    let xs := List.range n
    unless (count xs [] 0).1 == n.bits &&
        (count xs [true,true,true,false] 31).1 == (n+7).bits do
      throw (IO.userError "bad list count")
    for k in List.range (n+2) do
      let got := seek xs (word k 9) 3
      unless got.1 == xs[k]? && got.2 ≤ 3+(k+1)*(36*10+4) do
        throw (IO.userError "bad padded seek")
  IO.println "PASS binary count and seek handle 66 lengths, nonzero starts, padded keys and two missing positions per list"
  for k in List.range 65 do
    let xs := List.range (k+1)
    have pos : 0 < xs.length := by simp [xs]
    let b := xs.length.size
    for i in List.range xs.length do
      let tape := word i b ++ suffix
      let r := draw xs pos tape
      let prev := MeasuredDefaultFamilySampler.draw xs pos tape
      unless r.1 == some ((i,false),(suffix,b)) && prev.1 == r.1 && r.2 ≤ 5*prev.2 do
        throw (IO.userError "wrong key, state or charge")
    let allOnes := List.replicate (b*b) true
    let r := draw xs pos (allOnes ++ suffix)
    unless r.1 == some ((0,true),(suffix,b*b)) && (draw xs pos (allOnes.drop 1)).1.isNone do
      throw (IO.userError "wrong exhausted rejection state")
  IO.println "PASS all 2145 positions for lengths 1 through 65 retain the chosen element and suffix within five times the previous charge"
  IO.println "PASS every length defaults to the first element after b squared one bits and fails on the shorter all-ones prefix"
  let L := [13,17,19]
  unless (draw L (by decide) [true,true,false,true,false]).1 == some ((19,false),([false],4)) do
    throw (IO.userError "one rejection followed by final index failed")
  IO.println "PASS one rejected word followed by binary two selects the last element and preserves the unread bit"
  let A : BinaryFractionalWalkOracle.Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)
  let source := encode A w
  for src in [source,[],encode A (Vector.replicate 2 (Vector.replicate 2 BinaryRational.zero))] do
    for tape in [[],List.replicate 49 true ++ suffix,List.replicate 49 false ++ suffix] do
      let prev := ForwardFactorDraw.draw src tape
      let next := BinaryResidualDraw.draw src tape
      unless prev.1 == next.1 && next.2 ≤ 5*prev.2 &&
          BinaryJointDraw.draw src tape == JointShortDraw.draw src tape do
        throw (IO.userError "graph frame or fee diverged")
  let fallback := List.replicate 49 true ++ suffix
  unless (BinaryResidualDraw.draw source fallback).1.isSome &&
      (BinaryJointDraw.draw source fallback).isSome && (BinaryJointDraw.draw [] fallback).isNone do
    throw (IO.userError "missing graph output")
  IO.println "PASS both rational graph solvers match earlier frames for active, zero and malformed inputs on empty and long tapes"
