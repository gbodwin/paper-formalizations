import DirectedFlowCutGap.JointPriceReport
open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open ShortPriceMass (mass)
open ObservedPriceLoss (penalty)
open ComputedPriceLower (collect)
open JointPriceReport (inspect)

private def costs {n : ℕ} (q : Fin n → ℚ≥0) : Weights n :=
  Vector.ofFn fun i => Vector.ofFn fun _ =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (q i))).1

private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun i => Vector.ofFn fun j => i.val + 1 == j.val

def main : IO Unit := do
  let A : Adjacency 4 := Vector.replicate 4 (Vector.replicate 4 true)
  let xs : Weights 4 := costs fun _ => 1/16
  unless mass A xs 8 1 == 1 && penalty A xs 8 1 == 1 && mass A xs 8 2 == 0 &&
      penalty A xs 8 2 == 0 do
    throw (IO.userError "strict cutoff or summation failed")
  IO.println "PASS sixteen actual arcs have forbidden mass one at level one and mass zero at equality with the next cutoff"
  let ys : Weights 4 := costs fun _ => 3/32
  unless mass A ys 8 1 == 3/2 && penalty A ys 8 1 == 2 && penalty A ys 8 2 == 0 &&
      mass (path 4) ys 8 1 == 9/32 do
    throw (IO.userError "mass ceiling or nonarc treatment failed")
  IO.println "PASS the ceiling of three halves is two and the same matrix on a path counts only three actual arcs"
  let G := path 3
  let w : Weights 3 := costs fun i => if i.val == 0 then 1/3 else 2/3
  let r := inspect G w
  unless r.level == 1 && r.lower == 1 && r.multiplier == 1 && r.accepted &&
      r.cuts == JointShortList.run G w && r.cuts.length == 109 &&
      collect G w 6 r.level == 1 && JointPriceCertificate.passes G w do
    throw (IO.userError "nonempty report mismatch")
  IO.println "PASS the asymmetric path has level one, certified lower one, multiplier one and the identical 109-cut joint list"
  let z : Weights 3 := costs fun _ => 0
  let idle := inspect G z
  unless idle.level == 0 && idle.lower == 0 && idle.multiplier == 1 && idle.accepted &&
      idle.cuts == [∅] && collect G z 6 0 == 0 do
    throw (IO.userError "zero level or empty supremum mismatch")
  IO.println "PASS a zero-weight path has level and lower bound zero with the singleton empty cut"
  let chain := path 9
  let t : Weights 9 := costs fun i => if i.val < 7 then 11/100 else 23/100
  unless mass chain t 9 1 == 77/100 && penalty chain t 9 1 == 1 &&
      (ShortFamilyBenchmark.test chain t 9 1).isNone do
    throw (IO.userError "expected a genuinely refused probe at coefficient one")
  IO.println "PASS seven forbidden arcs weigh 77/100 and the nine-vertex path refuses coefficient one at horizon nine"
