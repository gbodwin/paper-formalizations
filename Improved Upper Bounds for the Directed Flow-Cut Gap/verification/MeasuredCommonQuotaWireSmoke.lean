import DirectedFlowCutGap.MeasuredCommonQuotaWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def original : Adjacency 6 :=
  #v[#v[false,true,false,false,false,false],#v[false,false,true,false,false,false],
     #v[false,false,false,true,false,false],#v[false,false,false,false,false,false],
     #v[false,false,false,false,false,true],#v[false,false,false,false,false,false]]

private def lengths : RationalEdgeThresholds.Weights 6 :=
  #v[#v[word (7/11),word (3/10),zero,zero,zero,zero],#v[zero,zero,word (3/5),zero,zero,zero],
     #v[zero,zero,zero,word (3/10),zero,zero],#v[zero,zero,zero,zero,zero,zero],
     #v[zero,zero,zero,zero,zero,word (1/2)],#v[zero,zero,zero,zero,zero,zero]]

def main : IO Unit := do
  let prepared := MeasuredCommonQuotaPreparation.prepare original lengths
  let expected : List (Finset (Fin 6 × Fin 6)) :=
    List.replicate 3 {(0,1)} ++ List.replicate 6 {(1,2)} ++ List.replicate 3 {(2,3)}
  unless decide (prepared.1 = some expected) do
    throw (IO.userError "the measured normalization changed the twelve ordered cuts")
  let mask := (MeasuredCommonArcs.scanMask original lengths).1
  let total := (MeasuredCommonQuotaPreparation.mass original lengths mask).1
  let q := (MeasuredCommonQuotaPreparation.normalized original lengths mask total).1
  unless decide ((decode total).value = 6/5 ∧
      RationalEdgeDecomposition.originalTotal original q = 1 ∧
      (decode q[0][0]).value = 0 ∧ (decode q[0][1]).value = 1/4 ∧ (decode q[1][2]).value = 1/2) do
    throw (IO.userError "the masked mass or normalized fraction changed")
  IO.println s!"PASS binary normalization produces the same twelve ordered quota cuts, fee={prepared.2}"

  let source := MeasuredRescaleWire.encode original lengths
  let shortDraw := MeasuredCommonQuotaWire.draw source 2 [false,false,false]
  let completeDraw := MeasuredCommonQuotaWire.draw source 2 [false,false,false,false,true,false,false,true]
  let some ⟨partialN, none⟩ := shortDraw.1 |
    throw (IO.userError "the truncated trial did not keep its framed tape failure")
  let some ⟨n, some ((some cut,paid),(suffix,used))⟩ := completeDraw.1 |
    throw (IO.userError "the completed trial did not return a cut")
  let correctCut := if dim : n = 6 then
      let cutAtSix : Finset (Fin 6 × Fin 6) := dim ▸ cut
      decide (cutAtSix = {(0,1)})
    else false
  unless partialN == 6 && correctCut &&
      used == 4 && suffix == [true,false,false,true] && decide (shortDraw.2 < completeDraw.2 ∧ 0 < paid) do
    throw (IO.userError "the quota draw changed its cut, suffix or reached fee")
  IO.println s!"PASS literal full draw leaves four unread bits, partial fee={shortDraw.2}, full fee={completeDraw.2}"

  let below : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let belowWeights : RationalEdgeThresholds.Weights 2 := #v[#v[zero,word (1/2)],#v[zero,zero]]
  let rejected := MeasuredCommonQuotaPreparation.prepare below belowWeights
  let separate : Adjacency 4 :=
    #v[#v[false,true,false,false],#v[false,false,false,false],
       #v[false,false,false,true],#v[false,false,false,false]]
  let splitWeights : RationalEdgeThresholds.Weights 4 :=
    #v[#v[zero,one,zero,zero],#v[zero,zero,zero,zero],#v[zero,zero,zero,one],#v[zero,zero,zero,zero]]
  let noCommon := MeasuredCommonQuotaPreparation.prepare separate splitWeights
  let malformed := MeasuredCommonQuotaWire.draw [] 2 [true]
  unless rejected.1.isNone && noCommon.1.isNone && malformed.1.isNone && decide (rejected.2 < noCommon.2) do
    throw (IO.userError "a guard admitted an out-of-scope graph")
  IO.println s!"PASS original and common-mass guards refuse, fees={rejected.2},{noCommon.2}, bad source fee={malformed.2}"
