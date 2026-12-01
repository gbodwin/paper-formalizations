import DirectedFlowCutGap.RationalOriginalEdgeDefaultDraw

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[true,false,false,false],#v[false,false,false,false]]

private def lengths : RationalEdgeThresholds.Weights 4 :=
  #v[#v[zero,word (1/8),zero,zero],#v[zero,zero,word (7/8),zero],
     #v[word (1/8),zero,zero,zero],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode cycle lengths
  let suffix : Bits := [true,false,true,false]
  let allRejected := List.replicate 16 true ++ suffix
  let some ⟨4,some ((cut,true),(rest,used))⟩ := RationalOriginalEdgeDefaultDraw.draw source allRejected |
    throw (IO.userError "the valid frame yielded no default cut after bounded rejection")
  unless decide (cut = {(1,2)}) && rest == suffix && used == 16 do
    throw (IO.userError "the bounded default changed the selected cut or unread tape")
  IO.println "PASS four rejected near-unit words return the first admissible cut after sixteen reads"
  let accepted := [false,false,false,false] ++ suffix
  let some ⟨4,some ((first,false),(remaining,read))⟩ := RationalOriginalEdgeDefaultDraw.draw source accepted |
    throw (IO.userError "the valid first word was not returned immediately")
  unless decide (first = cut) && remaining == suffix && read == 4 do
    throw (IO.userError "the first word changed the cut or unread suffix")
  let some ⟨4,none⟩ := RationalOriginalEdgeDefaultDraw.draw source (List.replicate 15 true) |
    throw (IO.userError "a missing bit was treated as a completed rejection")
  unless (RationalOriginalEdgeDefaultDraw.draw [] accepted).isNone do
    throw (IO.userError "the default entry accepted a malformed source")
  IO.println "PASS early success preserves its suffix and short tape or malformed graph produces no cut"
