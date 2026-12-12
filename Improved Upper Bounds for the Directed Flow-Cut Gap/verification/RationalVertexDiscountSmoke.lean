import DirectedFlowCutGap.RationalVertexDiscount
import DirectedFlowCutGap.RationalClippedThresholdDistance

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal modifiedWeight)
open RationalVertexDiscount (accept lower matrix)

private def chain (back : Bool) : Adjacency 12 :=
  Vector.ofFn fun i => Vector.ofFn fun j => (i.val+1 == j.val) || (back && j.val < i.val)

private def costs : Weights 12 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    if j.val < i.val then ⟨[true],(16 : ℕ).bits,by decide⟩
    else if j.val == i.val+1 then ⟨[true],(11 : ℕ).bits,by decide⟩
    else BinaryRational.one

def main : IO Unit := do
  let dense := chain true
  let w := costs
  let q := matrix w
  let old := ∑ e, min 1 (modifiedWeight dense w e)
  unless accept dense w && originalTotal dense w == 41/8 &&
      originalTotal dense q == 23/6 && old == 41/4 do
    throw (IO.userError "dense mass test or actual-arc filtering failed")
  IO.println "PASS 77 arcs on twelve vertices reduce mass from 41/8 to 23/6 while ordinary clipping yields 41/4"
  let ends : Fin 12 × Fin 12 := (0,11)
  unless (RationalClippedThresholdDistance.thresholdDemands dense w).contains ends &&
      (RationalClippedThresholdDistance.thresholdDemands dense q).contains ends do
    throw (IO.userError "the endpoint demand was lost")
  IO.println "PASS the reachable demand from vertex zero to eleven survives the discount"
  let sparse := chain false
  unless !accept sparse w && originalTotal sparse w == 1 && originalTotal sparse q == 13/12 &&
      lower 12 (1/24) == 0 && lower 12 (1/16) == 1/24 && lower 12 2 == 1 do
    throw (IO.userError "cutoff, positive floor, unit cap or refusal changed")
  IO.println "PASS removing backward arcs fails the mass test and cutoff equality, positive floor and unit cap agree"
