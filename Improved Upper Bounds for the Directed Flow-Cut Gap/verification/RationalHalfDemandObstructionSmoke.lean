import DirectedFlowCutGap.RationalHalfConflictFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalHalfConflictFactor (evaluate evaluateWithOddObstruction evaluateExact)

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def weightsHalf {n : ℕ} (A : Adjacency n) : Weights n := Vector.ofFn fun s => Vector.ofFn fun t =>
  if A[s.val][t.val] then half else BinaryRational.zero

private def oddWithShortcut : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[true,false,false,false],#v[true,true,false,false]]
private def shortcutOnly : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
private def chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def nonhalf : Weights 4 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if s.val == 3 && t.val == 1 then BinaryRational.one else (weightsHalf oddWithShortcut)[s.val][t.val]

def main : IO Unit := do
  let odd := weightsHalf oddWithShortcut
  unless decide (evaluate oddWithShortcut odd = none ∧ evaluateWithOddObstruction oddWithShortcut odd = some 2 ∧
      RationalInstanceEdgeFactor.least oddWithShortcut odd = 2) do
    throw (IO.userError "the connected shortcut should leave an independent odd demand obstruction")
  IO.println "PASS a half-weight graph with a direct shortcut has exact factor two in the obstruction test and the full evaluator"
  unless evaluateWithOddObstruction shortcutOnly (weightsHalf shortcutOnly) = none do
    throw (IO.userError "the shortcut-only graph supplies no odd obstruction")
  IO.println "PASS a shortcut without an odd demand obstruction declines the extended test"
  unless evaluateWithOddObstruction chain (weightsHalf chain) = some 1 do
    throw (IO.userError "the existing factor-one branch changed")
  IO.println "PASS the extended entry preserves the recognized half-weight path at exact factor one"
  unless evaluateWithOddObstruction oddWithShortcut nonhalf = none do
    throw (IO.userError "different actual weights must decline the odd-obstruction test")
  IO.println "PASS a non-half actual arc declines the obstruction even with an odd half-weight cycle"
  let residual := PaidOriginalDemandFactor.unitResidual oddWithShortcut nonhalf
  unless decide (evaluateWithOddObstruction residual nonhalf = some 2 ∧
      evaluateExact oddWithShortcut nonhalf = 2) do
    throw (IO.userError "unit payment should enable the exact half-weight branch")
  IO.println "PASS the total evaluator finds factor two through the paid residual half-weight test"
  unless evaluateExact shortcutOnly (weightsHalf shortcutOnly) = 0 do
    throw (IO.userError "the original empty cut must return zero after an inconclusive shortcut test")
  IO.println "PASS an inconclusive shortcut test preserves original factor zero"
  let quarter : BinaryRational.Fraction := ⟨[true],[false,false,true],by decide⟩
  let threeQuarters : BinaryRational.Fraction := ⟨[true,true],[false,false,true],by decide⟩
  let z := BinaryRational.zero
  let variableWeights : Weights 3 := #v[#v[z,quarter,z],#v[z,z,threeQuarters],#v[z,z,z]]
  unless decide (evaluateWithOddObstruction chain variableWeights = none ∧
      evaluateExact chain variableWeights = 1 ∧
      RationalInstanceEdgeFactor.least chain variableWeights = 1) do
    throw (IO.userError "the finite fallback must still find the exact factor for non-half weights")
  IO.println "PASS an unrecognized non-half path uses the finite fallback and returns exact factor one"
