import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def verify (length : ℚ≥0) (usesLargeBudget : Bool) : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let encoded := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat length)).1
  let w : RationalEdgeThresholds.Weights 2 := #v[#v[zero,encoded],#v[zero,zero]]
  let source := MeasuredRescaleWire.encode A w
  let family := RationalGuardedLargeBudgetEdgeFamily.family A w
  let required : Finset (Fin 2 × Fin 2) := {(0,1)}
  let expectedLength := if usesLargeBudget then 17 else 21
  unless RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w == usesLargeBudget &&
      family.cuts.length == expectedLength && family.cuts.all (fun cut => decide (cut = required)) do
    throw (IO.userError "the budget guard chose the wrong family")
  let width := FairBitWords.width family.cuts.length
  let suffix : Bits := [true,false,true,false]
  let tape := List.replicate width false++suffix
  let some ⟨2,some ((some picked,_),(rest,used))⟩ :=
      RationalGuardedLargeBudgetEdgeWire.draw source 1 tape |
    throw (IO.userError "the original edge frame did not reach a cut")
  unless decide (picked = required) && rest == suffix && used == width do
    throw (IO.userError "the original edge frame changed its cut or unread tape")
  let some ⟨m,some ((none,_),(afterExhausted,usedExhausted))⟩ :=
      RationalGuardedLargeBudgetEdgeWire.draw source 0 suffix |
    throw (IO.userError "exhaustion failed to preserve the parsed frame")
  unless m == 2 && afterExhausted == suffix && usedExhausted == 0 do
    throw (IO.userError "the zero-trial draw consumed tape")
  IO.println s!"PASS original edge frame budget branch {usesLargeBudget} with {family.cuts.length} cuts and exact unread tape"

private def verifyRejected : IO Unit := do
  let input : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,one,zero,zero]⟩
  unless (RationalGuardedLargeBudgetEdgeWire.draw [] 1 [false]).isNone &&
      (RationalGuardedLargeBudgetEdgeWire.draw (EncodedEdgeInput.encode input) 1 [false]).isNone do
    throw (IO.userError "the original frame accepted malformed bits or an explicit demand list")
  IO.println "PASS original edge frame rejects malformed and explicit-demand input"

def main : IO Unit := do
  verify 2 true
  verify 1 false
  verifyRejected
