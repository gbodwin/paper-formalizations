import DirectedFlowCutGap.RationalShortUniformWire

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[false,false,false]]

private def weights : Weights 3 :=
  #v[#v[word (1/4),word (1/2),zero],#v[zero,zero,word (1/2)],#v[zero,zero,zero]]

def main : IO Unit := do
  let observed := RationalShortUniformSearch.search graph weights
  match observed with
  | none => throw (IO.userError "the two-arc demand has no family")
  | some L =>
    let left := L.countP (fun X => decide ((0,1) ∈ X))
    let right := L.countP (fun X => decide ((1,2) ∈ X))
    let original := RationalEdgeThresholds.demands graph weights
    let count := RationalShortUniformSearch.familyCount graph weights
    unless L.length == 2 && left == 1 && right == 1 && count == 39 &&
        RationalShortUniformSearch.loss graph weights L == 1 &&
        L.all (fun X => !decide ((0,0) ∈ X) && RationalExactEdgeOracle.checkDemandCut graph original X) do
      throw (IO.userError "the exact two-cut optimum or original demand check changed")
    IO.println "PASS 39 families checked, two valid cuts at worst ratio 1, one occurrence per paid path arc and zero loops"
  let emptyGraph : Adjacency 1 := #v[#v[false]]
  let emptyWeights : Weights 1 := #v[#v[zero]]
  unless RationalShortUniformSearch.search emptyGraph emptyWeights == some [∅] &&
      RationalShortUniformSearch.familyCount emptyGraph emptyWeights == 1 do
    throw (IO.userError "the empty graph must return its one empty cut")
  IO.println "PASS zero eligible arcs yield the unique one-slot empty-cut family"
  let source := MeasuredRescaleWire.encode graph weights
  let suffix := [false,true,true]
  let summarize (low high : Bool) :=
    match RationalShortUniformWire.draw source 1 (low :: high :: suffix) with
    | some ⟨n,some ((some cut,_),(rest,used))⟩ =>
      let selected := (RetainedTapeInput.allPairs n).filter (fun e => decide (e ∈ cut))
      some (n,selected.map (fun e => (e.1.val,e.2.val)),rest,used)
    | _ => none
  let expectedLeft := some (3,[(0,1)],suffix,2)
  let expectedRight := some (3,[(1,2)],suffix,2)
  let first := summarize false false
  let second := summarize true false
  unless (first == expectedLeft && second == expectedRight) ||
      (first == expectedRight && second == expectedLeft) do
    throw (IO.userError "the two accepted words must return distinct demand cuts with their exact suffix")
  IO.println "PASS two accepted two-bit words select distinct original cuts with exact unread suffixes"
  match RationalShortUniformWire.draw source 1 (false :: true :: suffix) with
  | some ⟨n,some ((none,fee),(rest,used))⟩ =>
    unless n == 3 && fee > 0 && rest == suffix && used == 2 do
      throw (IO.userError "bounded rejection changed its recorded fee or unread suffix")
    IO.println "PASS an out-of-range word returns bounded rejection and its exact unread suffix"
  | _ => throw (IO.userError "the first out-of-range two-bit word must return bounded rejection")
  unless (RationalShortUniformWire.draw [] 1 suffix).isNone do
    throw (IO.userError "a malformed literal source reached the family search")
  IO.println "PASS malformed literal source yields no result"
