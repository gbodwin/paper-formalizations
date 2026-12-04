import DirectedFlowCutGap.RationalHalfConflictFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)
open RationalHalfConflictFactor (evaluate weightGuardWithWork)

private def path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
private def paddedHalf : Fraction := ⟨[true,false,false],[false,true,false,false],by decide⟩
private def unreducedHalf : Fraction := ⟨[true,true],[false,true,true],by decide⟩
private def weights (first second : Fraction) : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,first,z],#v[z,z,second],#v[z,z,z]]

private def budget : ℕ := HalfWeightScan.checkBudget 2 (Nat.size 3) 4

private def checkHalf (name : String) (q : Fraction) : IO Unit := do
  let result := HalfWeightScan.isHalf q
  unless result.1 && decide (result.2 ≤ 16 * (4 + 2) + 6) do
    throw (IO.userError s!"the {name} binary fraction did not compare equal to one half")
  IO.println s!"PASS {name} equals one half, comparison work {result.2}"

def main : IO Unit := do
  checkHalf "padded 1/2" paddedHalf
  checkHalf "unreduced 3/6" unreducedHalf
  let accepted := weights paddedHalf unreducedHalf
  let result := weightGuardWithWork path accepted
  unless result.1 && decide (result.2 ≤ budget ∧ evaluate path accepted = some 1) do
    throw (IO.userError "the path with padded and unreduced half weights should have exact factor one")
  IO.println s!"PASS path with two stored half weights has factor one, reached weight work {result.2}"
  let early := weights BinaryRational.one paddedHalf
  let late := weights paddedHalf BinaryRational.one
  let first := weightGuardWithWork path early
  let second := weightGuardWithWork path late
  unless !first.1 && !second.1 && decide (first.2 < second.2 ∧ second.2 ≤ budget) &&
      decide (evaluate path early = none ∧ evaluate path late = none) do
    throw (IO.userError "both paths must be declined, and the early failure must skip the second comparison")
  IO.println s!"PASS early and late refusal, reached weight work {first.2} and {second.2}"
