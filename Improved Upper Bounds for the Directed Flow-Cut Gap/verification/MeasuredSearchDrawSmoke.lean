import DirectedFlowCutGap.MeasuredSearchDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge allowedCorridorArcs)
open MeasuredRescaleWire (encode)
open MeasuredAutomaticSearch (result propose budget)
open StoredCorridorMaskedOracle (prepare)
open MeasuredSearchDraw (draw)

private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val+1=v.val)

private def unit (n : ℕ) : Weights n := Vector.replicate n (Vector.replicate n BinaryRational.one)
private def half : BinaryRational.Fraction := ⟨[true,false],[false,true,false],by decide⟩

private def checkSearch (p q : ℚ≥0) (expected : Edge 3) : Bool :=
  let A := path 3
  let w : Weights 3 := Vector.replicate 3 (Vector.replicate 3 half)
  let c : Edge 3 → ℚ≥0 := fun e => if e == (0,1) then p else q
  let plan := prepare A w ∅
  let hit := propose A plan.1 c
  let r := result A plan.1 c
  let d := demands A w
  let count := (allowedCorridorArcs A d ∅).length
  hit.1.val == [expected] && hit.1.val == (MeasuredCheckedFactorWire.exhaustive 3 A w 1 c).1.val &&
    count == 2 && r.visits > 1 && r.closures > 0 && r.priceChecks > 0 &&
    r.priceWork > 0 && r.closureWork > 0 && r.maskWork > 0 &&
    hit.2 ≤ budget 3 3 d.length (2^(count+1))

def main : IO Unit := do
  unless checkSearch (1/3) 2 (0,1) && checkSearch 2 (1/3) (1,2) &&
      checkSearch 0 0 (0,1) do
    throw (IO.userError "two-edge search changed price order, tie order, or measured work")
  IO.println "PASS the masked tree picks either cheaper arc and keeps the first zero-price tie with binary prices and closure charges"
  let source := encode (path 7) (unit 7)
  let tape := List.replicate 64 false ++ [true]
  let output := draw source tape
  let some ⟨7,.cut mask,rest⟩ := output.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "the searched seven-vertex path did not return a mask")
  unless mask == path 7 && rest == tape.drop 5 && output.2 > 0 do
    throw (IO.userError "the first-success path mask, charge or suffix failed")
  IO.println "PASS the seven-vertex graph uses the search branch and emits its six paid arcs with the exact tape suffix"
  let small := encode (path 2) (unit 2)
  let defaultTape := List.replicate 16 true ++ [false,true]
  unless draw small defaultTape == MeasuredAutomaticDraw.draw small defaultTape &&
      (draw small []).1.isNone && (draw [] tape).1.isNone &&
      MeasuredSearchScan.trialBudget [] == 0 do
    throw (IO.userError "threshold, short-tape or malformed dispatch changed")
  IO.println "PASS the path-length shortcut preserves the default mask and fee and malformed data has no search budget"
