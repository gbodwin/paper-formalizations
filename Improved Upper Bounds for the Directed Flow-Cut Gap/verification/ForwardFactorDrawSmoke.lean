import DirectedFlowCutGap.ForwardFactorDraw

open DirectedFlowCutGap
open ForwardFactorLoop (run extra)
open ForwardFactorDraw (draw)
open MeasuredRescaleWire (encode)

private def attempt (target i : ℕ) : Option ℕ × ℕ :=
  (if target ≤ i then some (i*i) else none,2*i+3)

def main : IO Unit := do
  for n in List.range 34 do
    for target in List.range 36 do
      let ref := RationalCheckedFactorScan.scan (attempt target) n
      let out := run (attempt target) n
      let r := min n (max 1 target)
      let chosen := if 0 < n && target ≤ n then some (r,r*r) else none
      unless out.1 == chosen && out.1 == ref.1 && out.2 == ref.2 + extra n r &&
          out.2 == r*(r+4)+extra n r && extra n r ≤ ForwardFactorBudget.budget n.size r do
        throw (IO.userError "forward selection, cumulative fee or control budget mismatch")
  IO.println "PASS 1224 scans across five binary carries preserve the first success or refusal and exact reached fees"
  let n := 2^40 + 1
  let first := run (attempt 1) n
  let later := run (attempt 5) n
  unless first == (some (1,1),5+extra n 1) && later == (some (5,25),45+extra n 5) do
    throw (IO.userError "large bound did not stop after the reached transitions")
  IO.println "PASS a 41-bit upper limit reaches just one or five trials with exact control and trial charges"
  let A : BinaryFractionalWalkOracle.Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let source := encode A (Vector.replicate 2 (Vector.replicate 2 BinaryRational.one))
  let zero := encode A (Vector.replicate 2 (Vector.replicate 2 BinaryRational.zero))
  let tape := List.replicate 16 true ++ [false,true]
  let old := DeferredLiftDraw.draw source tape
  let new := draw source tape
  unless old.1.isSome && new == (old.1,old.2+extra 2 1) && (draw source []).1.isNone &&
      draw [] tape == DeferredLiftDraw.draw [] tape && draw zero tape == DeferredLiftDraw.draw zero tape do
    throw (IO.userError "literal scan charge, tape or dispatch changed")
  IO.println "PASS a literal two-vertex draw adds exactly one transition and inactive and malformed frames skip the loop"
