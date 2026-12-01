import DirectedFlowCutGap.RationalResidualGuardedEdgeWire

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def suffix : Bits := [true,false,true,false]

private def dense : Adjacency 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (u ≠ v)

private def denseLengths (weight : Fin 4 → ℚ≥0) : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u =>
    Vector.ofFn fun v => if u = v then zero else word (weight u)

private def checkSingleton : IO Unit := do
  let w := denseLengths (fun u => if u = 0 then 1 else 1/4)
  let source := MeasuredRescaleWire.encode dense w
  unless RationalEdgeDecomposition.originalTotal dense w == 21/4 &&
      decide ((0,1) ∈ RationalEdgeThresholds.demands dense w) &&
      !RationalGuardedLargeBudgetEdgeFamily.useLargeBudget dense w do
    throw (IO.userError "expected a threshold demand outside the size-based guard")
  let some ⟨4,some (cut,rest)⟩ := RationalResidualGuardedEdgeWire.drawSingle source suffix |
    throw (IO.userError "the framed singleton cut was rejected")
  unless decide (cut = RationalExactEdgeOracle.arcSet dense) && cut.card == 12 && rest == suffix do
    throw (IO.userError "the framed singleton changed the cut or consumed tape")
  IO.println "PASS framed singleton cuts the dense threshold-demand graph at weight 21/4 and uses no bits"
  let small := MeasuredRescaleWire.encode dense (denseLengths (fun _ => 1/24))
  let some ⟨4,some (cut,rest)⟩ := RationalResidualGuardedEdgeWire.drawSingle small suffix |
    throw (IO.userError "the small original budget missed the empty cut")
  unless decide (cut = ∅) && rest == suffix do
    throw (IO.userError "the small original budget returned a wrong cut or tape")
  IO.println "PASS framed original weight below one returns the empty cut with unchanged tape"

private def checkResidualFamily : IO Unit := do
  let A : Adjacency 3 := #v[#v[false,true,true],#v[true,false,true],#v[false,false,false]]
  let light := word (1/5)
  let w : RationalEdgeThresholds.Weights 3 := #v[#v[zero,one,light],#v[light,zero,light],#v[zero,zero,zero]]
  let source := MeasuredRescaleWire.encode A w
  let L := RationalResidualGuardedEdgeFamily.cuts A w
  unless !RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w &&
      RationalResidualGuardedEdgeFamily.useResidualBudget A w &&
      (RationalResidualGuardedEdgeFamily.singleton A w).isNone &&
      RationalEdgeDecomposition.originalTotal A w == 8/5 &&
      RationalResidualBudgetEdgeFamily.residualTotal A w 2 == 6/5 &&
      L.length == 31 do
    throw (IO.userError "the rational residual guard failed to choose the vertex horizon")
  let width := FairBitWords.width L.length
  let some ⟨3,some ((some cut,_),(rest,used))⟩ :=
      RationalResidualGuardedEdgeWire.draw source 1 (List.replicate width false++suffix) |
    throw (IO.userError "the residual family did not return a cut")
  unless decide ((0,1) ∈ RationalEdgeThresholds.demands A w) &&
      decide ((0,1) ∈ cut) && decide (cut ⊆ RationalExactEdgeOracle.arcSet A) &&
      rest == suffix && used == 5 do
    throw (IO.userError "the residual family changed cut membership or the actual tape use")
  IO.println "PASS residual total 6/5 chooses 31 cuts at weight 8/5 and consumes five bits before the exact suffix"

private def checkRejected : IO Unit := do
  let light := MeasuredRescaleWire.encode dense (denseLengths (fun _ => 1/6))
  let some ⟨4,none⟩ := RationalResidualGuardedEdgeWire.drawSingle light suffix |
    throw (IO.userError "expected a valid frame outside the singleton guard")
  let explicit : EncodedEdgeInput.Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],[(0,1)],#v[zero,one,zero,zero]⟩
  let source := EncodedEdgeInput.encode explicit
  unless (RationalResidualGuardedEdgeWire.drawSingle [] suffix).isNone &&
      (RationalResidualGuardedEdgeWire.drawSingle source suffix).isNone &&
      (RationalResidualGuardedEdgeWire.draw source 1 suffix).isNone do
    throw (IO.userError "the residual wire accepted a malformed input or explicit demands")
  IO.println "PASS residual wire distinguishes a failed singleton guard from frame rejection"

def main : IO Unit := do
  checkSingleton
  checkResidualFamily
  checkRejected
