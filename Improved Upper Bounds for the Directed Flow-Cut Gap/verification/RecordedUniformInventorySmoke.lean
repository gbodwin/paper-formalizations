import DirectedFlowCutGap.RationalInstanceConstrainedUniform

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open RationalInstanceConstrainedUniform (constraints minimalInventory searchAtRecorded)

def main : IO Unit := do
  let path : Adjacency 7 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1 = t.val)
  let sixth : Fraction := ⟨[true],[false,true,true],by decide⟩
  let w : Weights 7 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val+1 = t.val then sixth else zero
  let choices := minimalInventory path w
  let (found, fee) := searchAtRecorded path w 1
  let some family := found
    | throw (IO.userError "no counted uniform family on the six-arc path")
  unless fee > 0 && choices.length == 6 && (constraints path w 1).card == 6 && family.length == 3 &&
      family.all (fun C => C.card == 1 && C ∈ choices &&
        RationalExactEdgeOracle.checkDemandCut path (RationalEdgeThresholds.demands path w) C) &&
      (RetainedTapeInput.allPairs 7).all
        (fun e => 3 * family.countP (fun C => decide (e ∈ C)) ≤ family.length) do
    throw (IO.userError "the counted family failed its demands, caps or horizon")
  let unit : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let (allPaid, paidFee) := searchAtRecorded unit unitWeights 1
  let (impossible, failedFee) := searchAtRecorded unit unitWeights 0
  unless allPaid.isSome && paidFee == 0 && impossible.isNone && failedFee > 0 do
    throw (IO.userError "wrong recorded fees or outcome for a unit arc")
  IO.println "PASS measured counts pay for reached compressions, with zero fee on the all-paid branch and positive fee on infeasibility"
