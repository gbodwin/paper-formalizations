import DirectedFlowCutGap.MeasuredUnitBudgetWire

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def lengths (last : ℚ≥0) : RationalEdgeThresholds.Weights 3 :=
  #v[#v[zero,word (1/5),zero],#v[zero,zero,word last],#v[zero,zero,zero]]

def main : IO Unit := do
  let suffix : Bits := [true,false,true,false]
  let w := lengths (4/5)
  let source := MeasuredRescaleWire.encode chain w
  let prepared := MeasuredUnitBudgetPreparation.prepare chain w
  let expected : List (Finset (Fin 3 × Fin 3)) := {(0,1)}::List.replicate 4 {(1,2)}
  unless decide (prepared.1 = some expected) do
    throw (IO.userError "the original-weight preparation changed the quota order")
  let tape := [false,false,false]++suffix
  let active := MeasuredUnitBudgetWire.draw source 1 tape
  let some ⟨3,some ((some chosen,_),(unread,used))⟩ := active.1 |
    throw (IO.userError "the charged original wire did not select a cut")
  unless decide (chosen = {(0,1)}) && used == 3 && unread == suffix &&
      active.2 ≤ MeasuredUnitBudgetWire.budget 3 source.length do
    throw (IO.userError "the charged original wire changed its cut, suffix, or fee bound")
  let short := MeasuredUnitBudgetWire.draw source 1 []
  let some ⟨3,none⟩ := short.1 | throw (IO.userError "short tape returned an incorrect optional result")
  unless active.2 == short.2 do
    throw (IO.userError "tape failure discarded the deterministic preparation charge")
  IO.println s!"PASS checked weight-one chain returns all five cuts with the exact three-bit draw and unread suffix, preparation charge {active.2}"
  let dense : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v => decide (u ≠ v)
  let denseW : RationalEdgeThresholds.Weights 4 :=
    Vector.ofFn fun u => Vector.ofFn fun v => if u = v then zero else word (1/12)
  let denseSource := MeasuredRescaleWire.encode dense denseW
  let inactive := MeasuredUnitBudgetWire.draw denseSource 1 (false::suffix)
  let some ⟨4,some ((some empty,_),(rest,reads))⟩ := inactive.1 |
    throw (IO.userError "the no-demand graph did not select its empty cut")
  unless decide (empty = ∅) && reads == 1 && rest == suffix &&
      inactive.2 ≤ MeasuredUnitBudgetWire.budget 4 denseSource.length do
    throw (IO.userError "the no-demand graph changed its empty cut, tape, or charge")
  IO.println s!"PASS dense unit-budget no-demand graph returns the empty cut with exact unread bits, preparation charge {inactive.2}"
  let explicit : EncodedEdgeInput.Input 3 :=
    ⟨chain,[(0,2)],Vector.ofFn fun i => let e := finProdFinEquiv.symm i; w[e.1.val][e.2.val]⟩
  for bad in [[],EncodedEdgeInput.encode explicit] do
    let rejected := MeasuredUnitBudgetWire.draw bad 1 suffix
    unless rejected.1.isNone && rejected.2 ≤ ChargedSourceAssembly.parseBudget bad.length+6 do
      throw (IO.userError "a denied original frame reached family preparation")
  let offBudget := MeasuredRescaleWire.encode chain (lengths 1)
  unless (MeasuredUnitBudgetWire.draw offBudget 1 suffix).1.isNone do
    throw (IO.userError "the charged original wire accepted a non-unit total")
  IO.println "PASS malformed and explicit-demand frames retain only parsing charges, and the non-unit total is rejected"
