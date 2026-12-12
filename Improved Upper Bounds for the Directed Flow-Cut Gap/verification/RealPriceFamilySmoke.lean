import DirectedFlowCutGap.ReachWidthCheck

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open ForbiddenReduction (reduce)
open ReachWidthCheck (check)
open WidthShortSearch (probe)
open ReducedForbiddenMass (support)

private def costs {n : ℕ} (q : ℚ≥0) : Weights n :=
  Vector.replicate n (Vector.replicate n
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1)

private def bits4 (mask : ℕ) : Adjacency 4 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    let offset := if j.val < i.val then j.val else j.val-1
    i != j && mask.testBit (3*i.val+offset)

def main : IO Unit := do
  let mut found := 0
  for i in [:4096] do
    let G := bits4 i
    let star := [7,56,448,3584].contains i
    let yes := check G Finset.univ
    unless yes == !star do throw (IO.userError s!"wrong width on mask {i}")
    if !yes then found := found + 1
  unless found == 4 do throw (IO.userError "wrong count")
  IO.println "PASS all 4096 loopless digraphs on four vertices pass the width-two test except the four outward stars"
  let A : Adjacency 8 := Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val < j.val)
  let w : Weights 8 := costs (1/20)
  unless check A Finset.univ && probe A w 16 1 && (support A w 16 1).card == 7 &&
      (RetainedTapeInput.allPairs 8).all (fun e =>
        decide (e ∈ support A w 16 1) == (e.1.val + 1 == e.2.val)) do
    throw (IO.userError "ordered graph reduction failed")
  IO.println "PASS the dense eight-vertex strict order keeps exactly the seven consecutive arcs at probe one"
  let B : Adjacency 6 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide (i.val < 3 ∧ 3 ≤ j.val)
  unless !(check B Finset.univ) && probe B (costs (1/16)) 12 1 &&
      (reduce B Finset.univ).card == 9 do
    throw (IO.userError "size should suffice despite width three")
  IO.println "PASS the directed three-by-three graph fails width two but keeps nine arcs within the twelve-arc budget"
  let K : Adjacency 10 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide (i.val < 5 ∧ 5 ≤ j.val)
  let t : Weights 10 := costs (1/32)
  unless !(check K Finset.univ) && !(probe K t 20 1) && probe K t 30 1 &&
      (support K t 30 1).card == 25 do
    throw (IO.userError "count cutoff mismatch")
  IO.println "PASS the same twenty-five arcs fail the size test at twenty and pass at thirty with no change in support"
  let G : Adjacency 5 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide (i.val = 0 ∨ (0 < i.val ∧ 0 < j.val))
  unless check G Finset.univ && !(check G (Finset.univ.filter fun e => e.1.val = 0)) do
    throw (IO.userError "restricted adjacency mismatch")
  IO.println "PASS a common sink component passes until its internal arcs are excluded from the tested support"
