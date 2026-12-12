import DirectedFlowCutGap.DiscountHeightMaximum

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open AutomaticDistanceDiscount (choose Source search demands)
open DiscountDistanceHeight (height)

private def chain (back : Bool) : Adjacency 12 :=
  Vector.ofFn fun i => Vector.ofFn fun j => (i.val+1 == j.val) || (back && j.val < i.val)

private def costs : Weights 12 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    if j.val < i.val then ⟨[true],(5 : ℕ).bits,by decide⟩
    else if j.val == i.val+1 then ⟨[true],(11 : ℕ).bits,by decide⟩
    else BinaryRational.one

def main : IO Unit := do
  let A := chain true
  let w := costs
  let some (.rooted i) := choose A w | throw (IO.userError "no automatic root")
  let table := RationalClippedThresholdDistance.rows (DiscountAuxiliaryGraph.complete 12)
    (DiscountAuxiliaryGraph.costs A (demands A w))
  let h := RationalClippedThresholdDistance.read table i
  unless i == 0 && (List.finRange 12).all (fun j => h j == (j.val : ℚ≥0)/24) &&
      RationalPotentialDiscount.accept A w h do
    throw (IO.userError "selected potential or local checks changed")
  IO.println "PASS the automatic search selects vertex zero and recovers all twelve i/24 heights on the dense graph"
  let empty : Adjacency 3 := Vector.replicate 3 (Vector.replicate 3 false)
  let D : List (Fin 3 × Fin 3) := [(0,2)]
  unless height empty D 2 0 == 0 && height empty D 0 2 == 1 && height empty D 2 1 == 1 do
    throw (IO.userError "reverse demand direction or completion failed")
  IO.println "PASS a reverse demand arc is free while the forward arc and an unrelated arc cost one"
  let unit : Weights 3 := Vector.replicate 3 (Vector.replicate 3 BinaryRational.one)
  let some .flat := choose empty unit | throw (IO.userError "flat branch skipped")
  unless (choose (chain false) w).isNone do
    throw (IO.userError "the bare chain should fail every candidate")
  IO.println "PASS a flat success needs no root and the bare eleven-arc chain rejects all roots"
