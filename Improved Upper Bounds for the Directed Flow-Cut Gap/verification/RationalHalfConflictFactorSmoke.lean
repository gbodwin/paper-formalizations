import DirectedFlowCutGap.RationalHalfConflictFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalHalfConflictFactor (evaluate)

private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
private def uniformHalf {n : ℕ} (A : Adjacency n) : Weights n := Vector.ofFn fun s => Vector.ofFn fun t =>
  if A[s.val][t.val] then half else BinaryRational.zero
private def isolatedArc : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def twoArcPath : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
private def oddCycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
private def evenCycle : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[false,false,false,true],#v[true,false,false,false]]
private def shortcut : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
private def paidCycle : Adjacency 4 :=
  #v[#v[false,true,false,true],#v[false,false,true,false],#v[true,false,false,false],#v[false,false,false,false]]
private def paidCycleWeights : Weights 4 :=
  let z := BinaryRational.zero
  #v[#v[z,half,z,BinaryRational.one],#v[z,z,half,z],#v[half,z,z,z],#v[z,z,z,z]]
private def unitWeights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if twoArcPath[s.val][t.val] then BinaryRational.one else BinaryRational.zero

def main : IO Unit := do
  unless evaluate isolatedArc (uniformHalf isolatedArc) = some 0 do
    throw (IO.userError "a half-weight arc alone produces no conflict")
  IO.println "PASS a single half-length arc has exact factor zero"
  unless evaluate twoArcPath (uniformHalf twoArcPath) = some 1 do
    throw (IO.userError "a single pair conflict should be two-colorable")
  IO.println "PASS a two-arc half-length path has exact factor one"
  unless decide (evaluate oddCycle (uniformHalf oddCycle) = some 2 ∧
      RationalInstanceEdgeFactor.least oddCycle (uniformHalf oddCycle) = 2) do
    throw (IO.userError "an odd cycle of arc conflicts requires factor two")
  IO.println "PASS the odd half-length cycle has factor two in both exact evaluators"
  unless evaluate evenCycle (uniformHalf evenCycle) = some 1 do
    throw (IO.userError "an even cycle of arc conflicts is two-colorable")
  IO.println "PASS the even half-length cycle has exact factor one"
  unless decide (evaluate shortcut (uniformHalf shortcut) = none ∧ evaluate twoArcPath unitWeights = none) do
    throw (IO.userError "a shortcut or different weight should decline the specialized test")
  IO.println "PASS a direct shortcut and a non-half weight both decline the specialized check"
  unless RationalHalfConflictFactor.evaluateAfterUnitPayment paidCycle paidCycleWeights = some 2 do
    throw (IO.userError "paying the unit arc should leave an odd half-weight conflict cycle")
  IO.println "PASS the paid-unit extension recognizes the mixed-weight graph at exact factor two"
