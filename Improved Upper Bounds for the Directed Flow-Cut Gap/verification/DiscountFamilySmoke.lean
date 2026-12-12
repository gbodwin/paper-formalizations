import DirectedFlowCutGap.AutomaticDiscountFamily

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open AutomaticDistanceDiscount (choose demands)
open AutomaticDiscountFamily (run)

private def arcs (loops : Nat) (back : Bool) : Adjacency 3 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (i.val+1 == j.val) || (back && j.val < i.val) || (i == j && i.val < loops)

private def costs : Weights 3 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    if j.val < i.val then ⟨(2 : ℕ).bits,(5 : ℕ).bits,by decide⟩
    else if i == j then ⟨[true],(6 : ℕ).bits,by decide⟩
    else ⟨[true],(2 : ℕ).bits,by decide⟩

def main : IO Unit := do
  let A := arcs 2 true
  let w := costs
  let some (.rooted i) := choose A w | throw (IO.userError "expected rooted search")
  let some L := run A w | throw (IO.userError "no priced family")
  let D := demands A w
  let a := L.countP fun X => decide ((0,1) ∈ X)
  let b := L.countP fun X => decide ((1,2) ∈ X)
  unless i == 0 && D == [(0,2)] && L.length == 85 && a+b == 85 &&
      min a b == 42 && L.all (fun X => X.card == 1 && checkDemandCut A D X) do
    throw (IO.userError "unexpected cuts or counts")
  IO.println "PASS a root-zero discount yields 85 verified singleton cuts split 42 and 43 across the two forward arcs"
  let B := arcs 0 false
  unless (run B w).isNone do
    throw (IO.userError "bare chain must miss")
  IO.println "PASS the automatic constructor declines the bare chain when all candidate masses exceed the original total"
  let empty : Adjacency 3 := Vector.replicate 3 (Vector.replicate 3 false)
  let some cuts := run empty w | throw (IO.userError "no empty family")
  unless cuts == [∅] do throw (IO.userError "empty family changed")
  IO.println "PASS the flat zero-budget graph returns exactly one empty cut"
  let flat := arcs 3 false
  let some .flat := choose flat w | throw (IO.userError "expected flat test to pass")
  let some other := run flat w | throw (IO.userError "missing flat family")
  let request := demands flat w
  unless request.contains (0,2) && request.length == 4 && other.length == 73 &&
      other.all (fun X => X.card == 1 && checkDemandCut flat request X &&
        (decide ((0,1) ∈ X) || decide ((1,2) ∈ X))) do
    throw (IO.userError "flat positive family changed")
  IO.println "PASS a positive flat case constructs 73 separating cuts and never uses the three discarded loops"
