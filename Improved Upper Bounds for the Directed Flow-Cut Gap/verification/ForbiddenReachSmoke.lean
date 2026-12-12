import DirectedFlowCutGap.BidirectedPriceGuarantee

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open ForbiddenReduction (reaches)
open ReducedForbiddenMass (support scaled)
open ReducedPriceCertificate (inspect)
open ShortPriceMass (mass)
open ObservedPriceLoss (penalty)

private def costs {n : ℕ} (q : ℚ≥0) : Weights n :=
  Vector.replicate n (Vector.replicate n
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1)

def main : IO Unit := do
  let A : Adjacency 6 := Vector.replicate 6 (Vector.replicate 6 true)
  let w : Weights 6 := costs (1/16)
  let R := support A w 12 1
  unless mass A w 12 1 == 9/4 && penalty A w 12 1 == 3 && R.card ≤ 10 &&
      0 < scaled A w 12 1 && scaled A w 12 1 ≤ 10/16 do
    throw (IO.userError "complete graph reduction or weights failed")
  IO.println "PASS at probe one the complete six-vertex graph drops from mass 9/4 to at most 10/16 using at most ten arcs"
  unless (RetainedTapeInput.allPairs 6).all (reaches A R) &&
      decide (∀ e ∈ R, reaches A (R.erase e) e = false) do
    throw (IO.userError "lost a route or kept a removable arc")
  IO.println "PASS all thirty-six ordered pairs remain reachable and removing any retained arc destroys its route"
  let D : Adjacency 10 := Vector.ofFn fun s => Vector.ofFn fun t =>
    decide (s.val < 5 ∧ 5 ≤ t.val)
  let y : Weights 10 := costs (1/21)
  unless (support D y 20 1).card == 25 && scaled D y 20 1 == 25/21 &&
      (support D y 20 2).card == 0 do
    throw (IO.userError "one-way bipartite case or threshold failed")
  IO.println "PASS a one-way five-by-five graph keeps all twenty-five arcs at probe one with scaled mass 25/21 and none at two"
  let P : Adjacency 3 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  let c : Weights 3 := costs (1/2)
  let r := inspect P c
  let old := JointPriceReport.inspect P c
  unless r.accepted && r.multiplier ≤ 2 && r.level == old.level && r.lower == old.lower &&
      r.cuts == old.cuts && r.cuts.length > 0 && r.cuts.all (fun X => decide (0 < X.card)) do
    throw (IO.userError "symmetric nonempty test failed")
  IO.println "PASS the bidirected half-weight path passes with nonempty cuts and the previous list, level and lower bound"
  let z := inspect P (costs 0)
  unless z.accepted && z.level == 0 && z.cuts == [∅] && z.multiplier == 1 do
    throw (IO.userError "zero test failed")
  IO.println "PASS the zero path has the singleton empty cut and multiplier one"
