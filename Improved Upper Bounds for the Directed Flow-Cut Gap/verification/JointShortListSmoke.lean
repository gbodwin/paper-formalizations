import DirectedFlowCutGap.JointShortDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower)
open RationalExactEdgeOracle (checkDemandCut)
open AutomaticDistanceDiscount (choose demands)
open JointShortList (run)
open JointShortCertificate (check)
open MinimumListLoss (score)

private def A : Adjacency 3 :=
  Vector.ofFn fun i => Vector.ofFn fun j => i.val+1 == j.val

private def weights (d : ℕ) : Weights 3 :=
  Vector.ofFn fun i => Vector.ofFn fun _ =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat
      ((if i.val == 0 then 1 else ((d+1 : ℕ) : ℚ≥0)) / ((d+2 : ℕ) : ℚ≥0)))).1

def main : IO Unit := do
  for d in [0,1,4] do
    let w := weights d
    let x := originalWeight A w
    let D := demands A w
    let L := TotalDiscountList.build A w
    let z := ShortFamilySearch.run A w 6
    let chosen := run A w
    let u := score x L
    let v := score x z.value
    let expected : ℚ≥0 := if d == 0 then 110/109 else if d == 1 then 114/109 else 126/109
    unless score x chosen == expected && z.level == 1 &&
        (choose A w).isSome == (d == 4) && (d != 1 || u == 3/2) &&
        score x (MinimumListLoss.better x z.value L) == expected do
      throw (IO.userError "wrong exact score or discount branch")
    unless chosen.length == 109 && chosen.all (checkDemandCut A D) &&
        score x chosen == min u v && check A w chosen (certifiedLower A w) &&
        !(check A w chosen 0) do
      throw (IO.userError "combined list check failed")
  IO.println "PASS three 109-cut lists attain exact worst ratios 110/109, 114/109 and 126/109 under both orders of comparison"
  IO.println "PASS the asymmetric one-third case improves 3/2 to 114/109 even though the original-budget discount is refused"
  IO.println "PASS the observed bound accepts certified factor one and rejects zero on each reachable three-vertex demand"
  let empty : Adjacency 3 := Vector.replicate 3 (Vector.replicate 3 false)
  let unit := weights 0
  let X := run empty unit
  unless X == [∅] && check empty unit X 0 && score (originalWeight empty unit) X == 0 do
    throw (IO.userError "empty instance failed")
  IO.println "PASS all zero actual weights select the one empty cut and certify zero"
  let pair : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let one : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)
  let source := MeasuredRescaleWire.encode pair one
  let need := JointShortDraw.bitsNeeded source
  let suffix := [true,false,true]
  let tape := List.replicate need false ++ suffix
  let some ⟨2,.cut flags,rest⟩ :=
      (JointShortDraw.draw source tape).bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "ordinary draw failed to decode")
  unless need == 49 && flags == pair && rest == tape.drop 7 do
    throw (IO.userError "ordinary draw mask or remainder changed")
  IO.println "PASS the joint two-vertex program emits the unit arc after one seven-bit word and preserves the remaining tape"
  let some ⟨2,.cut flags,residual⟩ :=
      (JointShortDraw.draw source (List.replicate need true ++ suffix)).bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "exhausted draw failed to decode")
  unless flags == pair && residual == suffix && (JointShortDraw.draw source [true]).isNone &&
      (JointShortDraw.draw [] tape).isNone && JointShortDraw.bitsNeeded [] == 0 do
    throw (IO.userError "fallback or malformed behavior changed")
  IO.println "PASS 49 rejected bits select the default with the exact suffix while short tape and malformed input are refused"
