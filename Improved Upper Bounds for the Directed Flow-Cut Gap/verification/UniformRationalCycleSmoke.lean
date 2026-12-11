import DirectedFlowCutGap.UniformRationalCycleFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def fraction (a b : ℕ) (positive : 0 < b) : Fraction :=
  ⟨a.bits,b.bits,by rwa [BinaryArithmetic.value_bits]⟩

private def cycle : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1

private def lengths (weight : Fraction) : Weights 18 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then weight else zero

def main : IO Unit := do
  let evaluate := UniformRationalCycleFactor.evaluate 18 cycle
  unless evaluate (lengths (fraction 1 3 (by decide))) == some 1 &&
      evaluate (lengths (fraction 1 4 (by decide))) == some 2 &&
      evaluate (lengths (fraction 2 7 (by decide))) == some 1 &&
      evaluate (lengths (fraction 1 18 (by decide))) == some 0 do
    throw (IO.userError "the exact rational factor classifier returned a wrong value")
  IO.println "PASS the 18-cycle certifies exact factors 1, 2, 1, and 0 at weights 1/3, 1/4, 2/7, and 1/18"

  let original := lengths (fraction 2 7 (by decide))
  let same := original.set 0 (original[0].set 1 (fraction 6 21 (by decide)))
  let different := original.set 0 (original[0].set 1 (fraction 2 8 (by decide)))
  let chord := cycle.set 0 (cycle[0].set 2 true)
  unless evaluate same == some 1 && (evaluate different).isNone &&
      (UniformRationalCycleFactor.evaluate 18 chord original).isNone do
    throw (IO.userError "the rational cycle check did not verify shape and exact arc equality")
  IO.println "PASS equivalent rational encodings agree, and an unequal arc or a chord refuses certification"

  let d := UniformRationalCycleFactor.threshold 2 7
  let family := List.ofFn (PeriodicCycleEdgeFactor.spacedCut (n:=18) d)
  let demands := RationalEdgeThresholds.demands cycle original
  let valid := family.all (RationalExactEdgeOracle.checkDemandCut cycle demands)
  let five := (List.finRange 18).all fun u =>
    family.countP (fun cut => decide (UniformCycleEdgeFactor.arc u ∈ cut)) == 5
  unless d == 4 && family.length == 18 && valid && five do
    throw (IO.userError "the rotated rational cycle cuts lost a demand or marginal count")
  IO.println "PASS the 18 rotations at weight 2/7 meet every threshold demand and include each arc five times"
