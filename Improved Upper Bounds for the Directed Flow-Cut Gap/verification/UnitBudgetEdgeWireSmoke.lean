import DirectedFlowCutGap.RationalUnitBudgetEdgeWire

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def lengths (last : ℚ≥0) : RationalEdgeThresholds.Weights 3 :=
  #v[#v[zero,word (1/5),zero],#v[zero,zero,word last],#v[zero,zero,zero]]

private def dense : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v => decide (u ≠ v)

def main : IO Unit := do
  let suffix : Bits := [true,false,true,false]
  let w := lengths (4/5)
  let oneCut : Finset (Fin 3 × Fin 3) := {(0,1)}
  let fourCut : Finset (Fin 3 × Fin 3) := {(1,2)}
  let cuts := RationalUnitBudgetEdgeFamily.cuts chain w
  unless RationalEdgeDecomposition.originalTotal chain w == 1 &&
      decide ((0,2) ∈ RationalEdgeThresholds.demands chain w) &&
      decide (cuts = oneCut::List.replicate 4 fourCut) do
    throw (IO.userError "the unit-budget quotas did not encode the nontrivial chain")
  let some ⟨3,some ((some cut,_),(rest,used))⟩ :=
      RationalUnitBudgetEdgeWire.draw (MeasuredRescaleWire.encode chain w) 1 ([false,false,false]++suffix) |
    throw (IO.userError "the unit-budget chain did not return a selected cut")
  unless decide (cut = oneCut) && rest == suffix && used == 3 do
    throw (IO.userError "the unit-budget chain changed its selected cut or unread tape")
  IO.println "PASS unit-budget chain returns all five quota cuts, with one and four copies, and an exact three-bit draw"
  let denseW : RationalEdgeThresholds.Weights 4 :=
    Vector.ofFn fun u => Vector.ofFn fun v => if u = v then zero else word (1/12)
  let some ⟨4,some ((some empty,_),(denseSuffix,denseUsed))⟩ :=
      RationalUnitBudgetEdgeWire.draw (MeasuredRescaleWire.encode dense denseW) 1 (false::suffix) |
    throw (IO.userError "the dense unit budget did not select its empty cut")
  unless decide (empty = ∅) && denseSuffix == suffix && denseUsed == 1 do
    throw (IO.userError "the dense unit budget changed the empty cut or tape")
  IO.println "PASS dense unit budget with no effective demand selects the empty cut and preserves its suffix"
  let wrong := MeasuredRescaleWire.encode chain (lengths 1)
  unless (RationalUnitBudgetEdgeWire.draw wrong 1 suffix).isNone &&
      (RationalUnitBudgetEdgeWire.draw [] 1 suffix).isNone do
    throw (IO.userError "the unit-budget sampler accepted an invalid frame or budget")
  IO.println "PASS the unit-budget sampler rejects malformed and off-budget original frames"
