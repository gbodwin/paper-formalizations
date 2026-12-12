import DirectedFlowCutGap.MeasuredPrunedDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge allowedCorridorArcs)
open RationalWeakFamily (penalizedCosts)
open MeasuredRescaleWire (encode)
open MeasuredPrunedDraw (draw)
open CheckedPrunedHistory (verdict)

private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u.val+1=v.val)

private def unit (n : ℕ) : Weights n := Vector.replicate n (Vector.replicate n BinaryRational.one)
private def half : BinaryRational.Fraction := ⟨[true,false],[false,true,false],by decide⟩
private def paddedZero : BinaryRational.Fraction := ⟨[false,false],[true,false],by decide⟩

private def checkPair (b : ℕ) (p q : ℚ≥0) (want : Option (Edge 4)) : Bool :=
  let A := path 4
  let w : Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val == 1 && t.val == 2 then paddedZero else half
  let c : Edge 4 → ℚ≥0 := fun e => if e == (0,1) then p else q
  let prices := penalizedCosts (originalWeight A w) b c
  let full := (StoredCorridorMaskedOracle.prepare A w ∅).1
  let tiny := (MeasuredZeroPricePlan.plan A w 3).1
  let prior := CheckedPrunedHistory.next A w b full prices
  let fresh := CheckedPrunedHistory.next A w b tiny prices
  (allowedCorridorArcs A (demands A w) ∅).length == 3 &&
    MeasuredPrunedTrial.count A w == 2 &&
    verdict prior == verdict fresh && verdict fresh == want.map (fun e => {e}) &&
    (want.isSome || (prior.1.1 == {(1,2)} && fresh.1.1 != prior.1.1))

def main : IO Unit := do
  unless checkPair 5 1 3 (some (0,1)) && checkPair 1 1 3 (some (0,1)) && checkPair 1 3 1 (some (2,3)) &&
      checkPair 1 1 1 (some (0,1)) do
    throw (IO.userError "a zero arc changed an accepted minimum or its tie order")
  IO.println "PASS a padded zero drops the search from three candidates to two and preserves both minima and the first tie"
  unless checkPair 0 3 3 none do
    throw (IO.userError "a changed suggestion failed to preserve refusal")
  IO.println "PASS the generic checker at budget factor zero rejects two different suggestions"
  let A := path 2
  let w := unit 2
  let source := encode A w
  let tape := List.replicate 16 true ++ [false,true]
  let out := draw source tape
  let prior := MeasuredAutomaticDraw.draw source tape
  let low := MeasuredPrunedTrial.searched A w 1 2 source.length
  unless MeasuredPrunedScan.measure source == (source.length,source.length) &&
      MeasuredPrunedScan.measure [] == (0,0) && out.1.isSome && out.1 == prior.1 && out.2 == prior.2 + source.length &&
      (low.1.map List.length == some 11) && low.2 > 0 &&
      (draw source []).1.isNone && (draw [] tape).1.isNone && MeasuredPrunedScan.trialBudget [] == 0 do
    throw (IO.userError "unexpected searched family, threshold fee, or malformed dispatch")
  IO.println "PASS direct empty-residual search gives eleven slots and the literal shortcut adds one recorded length charge"
