import DirectedFlowCutGap.RationalHalfConflictFactor

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalHalfConflictFactor (evaluateWithOddObstruction evaluateWithComplementaryCertificate evaluateExact)

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def uniformHalf {n : ℕ} (A : Adjacency n) : Weights n := Vector.ofFn fun s => Vector.ofFn fun t =>
  if A[s.val][t.val] then half else BinaryRational.zero

private def longPathWithShortcuts : Adjacency 4 :=
  #v[#v[false,true,true,false],#v[false,false,true,true],#v[false,false,false,true],#v[false,false,false,false]]
private def shortcut : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]

def main : IO Unit := do
  let w := uniformHalf longPathWithShortcuts
  unless decide (evaluateWithOddObstruction longPathWithShortcuts w = none ∧
      evaluateWithComplementaryCertificate longPathWithShortcuts w = some 1 ∧
      evaluateExact longPathWithShortcuts w = 1) do
    throw (IO.userError "both complementary cuts must cut the original demand across the shortcuts")
  IO.println "PASS both complementary cuts meet the long original demand and certify exact factor one"
  unless evaluateWithComplementaryCertificate shortcut (uniformHalf shortcut) = some 0 do
    throw (IO.userError "the exact original empty-cut test should certify zero despite a shortcut")
  IO.println "PASS the shortcut-only instance has exact factor zero"
