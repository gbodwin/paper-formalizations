import DirectedFlowCutGap.RationalPotentialDiscount

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalPotentialDiscount (accept steps ordered matrix offset)

private def dense : Adjacency 12 := Vector.ofFn fun i => Vector.ofFn fun j =>
  decide (i.val+1 = j.val ∨ j.val < i.val)

private def costs : Weights 12 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    if j.val < i.val then ⟨[true],(5 : ℕ).bits,by decide⟩
    else if j.val == i.val+1 then ⟨[true],(11 : ℕ).bits,by decide⟩
    else BinaryRational.one

private def chainHeight (i : Fin 12) : ℚ≥0 := (i.val : ℚ≥0) / 24

def main : IO Unit := do
  let w := costs
  let A := dense
  let tilted := matrix chainHeight w
  unless !RationalVertexDiscount.accept A w && !accept A w (fun _ => 0) &&
      accept A w chainHeight && originalTotal A w == 71/5 &&
      originalTotal A (matrix (fun _ => 0) w) == 1319/60 &&
      originalTotal A tilted == 1343/120 do
    throw (IO.userError "directional mass or endpoint order failed")
  IO.println "PASS the flat test exceeds 71/5 but the directional test lowers the same graph to 1343/120"
  let endpoints : Fin 12 × Fin 12 := (0,11)
  unless (RationalClippedThresholdDistance.thresholdDemands A w).contains endpoints &&
      (RationalClippedThresholdDistance.thresholdDemands A tilted).contains endpoints &&
      offset chainHeight (0,1) == 1/24 && offset chainHeight (11,0) == 13/24 do
    throw (IO.userError "direction or endpoint changed")
  IO.println "PASS the forward step uses the exact floor and the long backward discount preserves the endpoint demand"
  let steep := fun i : Fin 12 => (i.val : ℚ≥0) / 12
  let reversed := fun i : Fin 12 => ((11-i.val : ℕ) : ℚ≥0) / 264
  unless !steps A steep && !accept A w steep && steps A reversed &&
      !ordered A w reversed && !accept A w reversed do
    throw (IO.userError "steep or reversed certificate accepted")
  IO.println "PASS a steep potential violates the local step and a small descending potential violates only the endpoint order among those two tests"
