import DirectedFlowCutGap.PricedOracleFamily
import DirectedFlowCutGap.MeasuredFallbackBinaryControls

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (decode zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge checkDemandCut)
open RationalOriginalEdgeFamily (buildUsing horizon lightMass)
open StoredPriceOracleHistory (RecordedOracle raiseWith)

private def chain : Adjacency 10 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1=t.val)

private def chainWeights : Weights 10 :=
  let ninth := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1/9))).1
  Vector.ofFn fun s => Vector.ofFn fun t => if chain[s.val][t.val] then ninth else zero

private def arcs : List (Edge 10) :=
  (List.finRange 9).map fun i => (i.castSucc,i.succ)

private def chooseCheapest (ordered : List (Edge 10)) (c : Edge 10 → ℚ≥0) :
    Finset (Edge 10) :=
  match ordered with
  | [] => ∅
  | first :: rest =>
    {rest.foldl (fun least e => if c e < c least then e else least) first}

private def recordedCheapest (ordered : List (Edge 10)) : RecordedOracle (10 * 10) :=
  fun prices =>
    let cut := BinaryLightCorridorHistory.indexedOracle finProdFinEquiv (chooseCheapest ordered)
      (fun i => (decode prices[i.val]).value)
    -- These fixture counters test accumulation and have no runtime interpretation.
    ((cut, ⟨3, 1, 0, 0⟩), 5)

def main : IO Unit := do
  let left := (buildUsing chain chainWeights 1 10 (chooseCheapest arcs)).cuts
  let right := (buildUsing chain chainWeights 1 10 (chooseCheapest arcs.reverse)).cuts
  let D := RationalEdgeThresholds.demands chain chainWeights
  unless left != right && left.length == right.length && 0 < left.length &&
      decide (lightMass chain chainWeights 1 10 ≤ 1/4) do
    throw (IO.userError "distinct tie choices must preserve the chosen length and light-mass guard")
  for family in [left,right] do
    unless family.all (checkDemandCut chain D) do
      throw (IO.userError "one oracle returned a cut that misses an original demand")
    for e in arcs do
      unless 9*(family.countP fun X => decide (e ∈ X)) ≤ 8*family.length do
        throw (IO.userError "an arc exceeds its original-factor marginal bound")
  IO.eprintln s!"PASS two noncanonical chain oracles give distinct valid ordered {left.length}-cut families with the same original marginal bound"
  let rounds := horizon chain chainWeights 1 10
  let parameters := MeasuredFallbackBinaryControls.parameters 10 1
  let leftStored := raiseWith chain chainWeights rounds parameters.cutoff parameters.rate parameters.step
    (recordedCheapest arcs)
  let rightStored := raiseWith chain chainWeights rounds parameters.cutoff parameters.rate parameters.step
    (recordedCheapest arcs.reverse)
  unless leftStored.1.1.1.cuts == left && rightStored.1.1.1.cuts == right do
    throw (IO.userError "stored indexed history changed one of the ordered cut lists")
  unless leftStored.1.2.priceUnits + leftStored.2 == 8 * rounds &&
      rightStored.1.2.priceUnits + rightStored.2 == 8 * rounds do
    throw (IO.userError "the two fixture counters must accumulate once per reached price row")
  IO.eprintln s!"PASS stored histories preserve both cut orders and accumulate {8 * rounds} fixture oracle units each"
