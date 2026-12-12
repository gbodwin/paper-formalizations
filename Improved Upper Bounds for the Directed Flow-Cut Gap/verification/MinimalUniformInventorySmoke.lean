import DirectedFlowCutGap.RationalInstanceConstrainedUniform

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalInstanceConstrainedUniform (constraints minimalInventory searchAt)

def main : IO Unit := do
  let path : Adjacency 5 :=
    #v[#v[false,true,false,false,false],#v[false,false,true,false,false],
      #v[false,false,false,true,false],#v[false,false,false,false,true],
      #v[false,false,false,false,false]]
  let quarter : Fraction := ⟨[true],[false,false,true],by decide⟩
  let w : Weights 5 :=
    #v[#v[zero,quarter,zero,zero,zero],#v[zero,zero,quarter,zero,zero],
      #v[zero,zero,zero,quarter,zero],#v[zero,zero,zero,zero,quarter],#v[zero,zero,zero,zero,zero]]
  let choices := minimalInventory path w
  unless choices.length == 4 && choices.all (fun C => C.card == 1) do
    throw (IO.userError "expected one minimal cut for each of the four path arcs")
  let some family := searchAt path w 1
    | throw (IO.userError "no family on the four-arc path")
  unless (constraints path w 1).card == 4 && 2 ≤ family.length && family.length ≤ 5 &&
      family.all (fun C => C ∈ choices &&
        RationalExactEdgeOracle.checkDemandCut path (RationalEdgeThresholds.demands path w) C) &&
      (RetainedTapeInput.allPairs 5).all
        (fun e => 2 * family.countP (fun C => decide (e ∈ C)) ≤ family.length) do
    throw (IO.userError "the minimal family failed its demands, caps or horizon")
  IO.println s!"PASS four active caps use four inclusion-minimal choices and the family returns {family.length} cuts"
